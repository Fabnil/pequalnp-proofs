"""Replay the guarded latch, its raw order and its joint ANF."""


def update(p, state, phase, clock_colour, target, tap_mask, mode=0):
    m = 1 << (p - 1)
    width = 8 * m * m
    x = state // 2
    word, rem = divmod(x, 2 * m)
    carry, tail = divmod(rem, m)
    digit = word & 1
    upper = int(word >= 2 * m)
    if not phase:
        result = min(state, width - 1)
    elif upper:
        low = (m // 2) * digit + (tail // 2 if not carry else m // 2 - 1)
        result = 2 * m * (word - m - digit + mode) + m * (digit & carry) + low
    else:
        low = (m // 2) * (digit ^ carry) + (1 - carry) * (tail // 2)
        result = 2 * m * (word // 2) + m * (digit & carry) + low
    source_tap = bin(x & tap_mask).count("1") % 2
    scratch = 1 ^ clock_colour ^ target ^ mode ^ ((1 - upper) * (1 - carry) * source_tap)
    return 2 * result + scratch


def verify_order(p, tap_mask):
    width = 1 << (2 * p + 2)
    for mode in (0, 1):
        for colour in (0, 1):
            for phase in (0, 1):
                prev = 0
                for state in range(width):
                    output = update(p, state, phase, colour, 0, tap_mask, mode)
                    assert prev <= output < width, (p, mode, colour, phase, state)
                    prev = output


def verify_degree(p, tap_mask):
    width = 1 << (2 * p + 2)
    coefficients = []
    for raw in range(64 * width):
        state = raw % width
        phase = (raw // width) & 1
        cube = (raw // (2 * width)) & 7
        target = (raw // (16 * width)) & 1
        mode = raw // (32 * width)
        coefficients.append(update(p, state, phase, int(cube == 7), target, tap_mask, mode))
    for bit in range((len(coefficients) - 1).bit_length()):
        coordinate = 1 << bit
        for raw in range(len(coefficients)):
            if raw & coordinate:
                coefficients[raw] ^= coefficients[raw ^ coordinate]
    assert all(term == 0 for raw, term in enumerate(coefficients) if bin(raw).count("1") > 3)


def verify_latch(p, tap_mask):
    m = 1 << (p - 1)
    blocks = 0
    for work in range(m // 2):
        test = bin((2 * work) & (tap_mask >> 1)).count("1") % 2
        for old_flag in (0, 1):
            for initial_scratch in (0, 1):
                for target in (0, 1):
                    for challenges in ((0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)):
                        state = 2 * (2 * m + 2 * work + old_flag) + initial_scratch
                        flag, scratch = old_flag, initial_scratch
                        for challenge in challenges:
                            for slot in range(2 * p):
                                state = update(p, state, int(slot >= p), challenge, target, tap_mask)
                            flag &= scratch
                            scratch = 1 ^ challenge ^ target ^ test
                            exp = 2 * (2 * m + 2 * work + flag) + scratch
                            assert state == exp, (p, work, target, challenges, state, exp)
                            blocks += 1
    return blocks


def verify_candidate_schedule(p):
    m = 1 << (p - 1)
    count = 0
    for work in range((m - 2) // 2):
        for challenges in ((0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)):
            state = 2 * (2 * m + 2 * work + 1) + 1
            for mode, colours in ((0, challenges), (1, challenges[:2])):
                for colour in colours:
                    for slot in range(2 * p):
                        state = update(p, state, int(slot >= p), colour, 0, 0, mode)
            expected_work = work + int(not any(challenges))
            assert state // 2 == 2 * m + 2 * expected_work + 1, (p, work, challenges, state)
            count += 1
    return count


if __name__ == "__main__":
    for p in (4, 8):
        mask = (1 << (p - 1)) - 4
        verify_order(p, mask)
        count = verify_latch(p, mask)
        candidates = verify_candidate_schedule(p)
        print(f"p={p}: both modes ordered; {count} state-dependent blocks; {candidates} complete candidate runs")
    verify_degree(4, 4)
    print("joint cubic ANF verified with a cubic clock colour, a work tap and both modes")
