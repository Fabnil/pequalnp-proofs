from itertools import product
from random import Random


def step(k, extra, width, work, rails, right, alpha, beta):
    place = 1 << k
    high_scale = place << extra
    states = 8 * place * high_scale
    word, rest = divmod(work, 2 * place)
    carry, tail = divmod(rest, place)
    high_half = word >= 2 * high_scale
    if not right:
        new_work = min(2 * work + (rails >> (width - 1)), states - 1)
        new_rails = (1 << width) - 1 if high_half else (2 * rails) % (1 << width)
        return new_work, new_rails

    parity = word % 2
    new_word = word - high_scale if high_half else word // 2
    new_carry = parity & carry
    new_tail = (place // 2) * (parity ^ carry) + (1 - carry) * (tail // 2)
    new_work = 2 * place * new_word + place * new_carry + new_tail
    bit1, bit2 = (word >> 1) & 1, (word >> 2) & 1
    fresh = 1 ^ (alpha & (1 ^ bit1)) ^ (beta & (1 ^ bit1 ^ bit2))
    new_rails = fresh << (width - 1)
    if not carry:
        new_rails |= ((tail % 2) << (width - 2)) | (rails >> 2)
    return new_work, new_rails


def block(k, extra, width, work, rails, controls):
    phase_length = k + 1 + extra
    for slot, (alpha, beta) in enumerate(controls):
        work, rails = step(k, extra, width, work, rails, slot >= phase_length, alpha, beta)
    return work, rails


def target_step(k, extra, work, rails, right, tap, execute, command):
    width = extra + 1
    new_work, _ = step(k, extra, width, work, rails, right, 0, 0)
    place = 1 << k
    high_scale = place << extra
    word, rest = divmod(work, 2 * place)
    carry, tail = divmod(rest, place)
    if not right:
        new_rails = (1 << width) - 2 if word >= 2 * high_scale else (2 * rails) % (1 << width)
        return new_work, new_rails | command
    fresh = 1 ^ execute ^ (bin((word >> 1) & tap).count("1") % 2)
    new_rails = (fresh << extra) | command
    if not carry:
        new_rails |= ((tail % 2) << (extra - 1)) | ((rails >> 2) & ~1)
    return new_work, new_rails


def tap_of(target, bits):
    symbols = [(target >> (bits - i - 1)) & 1 for i in range(bits)]
    coefficients = [1]
    for count in range(1, bits + 1):
        feedback = sum(coefficients[count - i - 1] * symbols[i] for i in range(count)) % 2
        coefficients.append(1 ^ feedback)
    return sum(c << i for i, c in enumerate(coefficients))


def target_block(k, extra, work, rails, tap, execute, command):
    phase_length = k + 1 + extra
    for slot in range(2 * phase_length):
        work, rails = target_step(k, extra, work, rails, slot >= phase_length, tap, execute, command)
    return work, rails


def replay():
    rng = Random(412)
    raw_checks = 0
    for k in (1, 2, 3, 5):
        m = 1 << k
        states = 32 * m * m
        for phase, alpha, beta in product(range(2), repeat=3):
            previous = 0
            for raw in range(states * 8):
                work, rails = divmod(raw, 8)
                out_work, out_rails = step(k, 2, 3, work, rails, phase, alpha, beta)
                value = 8 * out_work + out_rails
                assert previous <= value, (k, phase, alpha, beta, raw, previous, value)
                previous = value
                raw_checks += 1

    compact_checks = 0
    for k in (1, 5, 13):
        m = 1 << k
        p = k + 3
        if k <= 5:
            inputs = product(range(m), range(2), range(2), range(2), range(2))
        else:
            inputs = ((rng.randrange(m), *[rng.randrange(2) for _ in range(4)]) for _ in range(1000))
        for w, ready, sample, alpha, beta in inputs:
            consumed = ready & sample
            if w + consumed == m:
                continue
            controls = [(rng.randrange(2), rng.randrange(2)) for _ in range(2 * p)]
            controls[-2] = (alpha, beta)
            end_work, end_rails = block(k, 2, 3, 2 * m + w, 4 + 2 * ready + sample, controls)
            assert end_work == 2 * m + w + consumed
            assert end_rails >> 1 == 3 - consumed
            if not consumed:
                upper = (w >= m // 2)
                expected = 1 ^ (alpha & (1 ^ upper)) ^ (beta & upper)
                assert end_rails % 2 == expected
            compact_checks += 1

    delayed_checks = 0
    for k, extra in ((3, 4), (9, 6), (7, 8)):
        m = 1 << k
        p = k + 1 + extra
        for _ in range(500):
            w = rng.randrange(m - 1)
            rails = rng.randrange(1 << (extra + 1))
            padding, sample = divmod(rails, 2)
            expected = (padding + ((padding % 2) & sample)) // (1 << extra)
            result, _ = block(k, extra, extra + 1, 2 * m + w, rails, [(0, 0)] * (2 * p))
            assert result == 2 * m + w + expected
            delayed_checks += 1

    target_checks = 0
    for bits, k in ((1, 3), (2, 9), (3, 7)):
        extra = 2 * (bits + 1)
        m = 1 << k
        spacing = m >> bits
        recovery = (extra + 1).bit_length()
        extent = 1 << ((spacing * (recovery + 1)).bit_length())
        for target, initial, command in product(range((1 << bits) - 1), range(1 << bits), range(2)):
            work = 2 * m + initial * spacing
            rails = rng.randrange(1 << extra) << 1
            if rails >> 1 != (1 << extra) - 1:
                rails |= rng.randrange(2)
            tap = tap_of(target, bits)
            for execute in (0, 1):
                for _ in range(extent):
                    work, rails = target_block(k, extra, work, rails, tap, execute, command)
            expected = initial + int(initial == target and command)
            assert work == 2 * m + expected * spacing, (bits, target, initial, command, work)
            assert not (rails >> 1 == (1 << extra) - 1 and rails & 1)
            target_checks += 1

    print(f"Full raw-order checks: {raw_checks}")
    print(f"Exact compact feedback blocks: {compact_checks}")
    print(f"Delayed-carry blocks with extra offset: {delayed_checks}")
    print(f"Exact target commands: {target_checks}")


if __name__ == "__main__":
    replay()
