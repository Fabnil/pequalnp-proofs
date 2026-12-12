from itertools import combinations
from random import Random

WIDTH = 32
PARITY = [bin(value).count("1") % 2 for value in range(8)]


def state_update(x, sign, feedback, control_slope, taps):
    control = x >> 4
    queue = x & 15
    if queue >> 3 == sign:
        upper_queue = queue & 7
        output_control = control
    else:
        upper_queue = 7 * control
        output_control = 1 ^ sign
    last = feedback ^ (control_slope & output_control) ^ PARITY[taps & upper_queue]
    return 16 * output_control + 2 * upper_queue + last


def sign_at(slot, phase):
    return phase ^ ((slot >> 1) & 1)


def ideal(slot, phase):
    return sum(sign_at(slot + index, phase) << (3 - index) for index in range(4))


def run(x, feedback, phase, control_slope, taps, left=0):
    for slot in range(left, len(feedback)):
        x = state_update(x, sign_at(slot, phase), feedback[slot], control_slope, taps)
    return x


def first_nonzero(coarse_width, base_values, slopes, quadratic):
    for residue, bit in enumerate(base_values):
        if bit:
            return residue
    differences = [slope ^ slopes[0] for slope in slopes]
    relative_mask = differences[1] | differences[2] | differences[3]
    differing_unit = relative_mask & -relative_mask
    limit = 1 << coarse_width
    limit -= 2
    cutoff = min(limit, differing_unit) if differing_unit else limit
    first_unit = slopes[0] & -slopes[0]
    first_pair = min(quadratic, default=limit)
    candidates = [first_pair] + ([first_unit] if first_unit else [])
    first = min(candidates)
    if first < cutoff:
        return 4 * first
    if differing_unit and differing_unit < limit:
        current = bool(slopes[0] & differing_unit)
        for residue, difference in enumerate(differences):
            if current ^ bool(difference & differing_unit):
                return 4 * differing_unit + residue
        raise AssertionError("relative difference at selected bit must be nonzero")
    return None


def predicted_map(feedback, phase, control_slope, taps, coarse_width, slopes, quadratic):
    length = len(feedback)
    pivot_slot = length - 4
    fixed = [
        run(31 * control, feedback, phase, control_slope, taps, pivot_slot)
        for control in range(2)
    ]
    toggle = run(
        16 * phase + 15 * (1 ^ phase), feedback, phase, control_slope, taps, pivot_slot
    )
    table = []
    for x in range(WIDTH):
        control = x >> 4
        initial_queue = x & 15
        if initial_queue != ideal(0, phase):
            first_failure = next(
                slot
                for slot in range(4)
                if ((initial_queue >> (3 - slot)) & 1) != sign_at(slot, phase)
            )
            table.append(toggle if control == sign_at(first_failure, phase) else fixed[control])
            continue
        base = [
            feedback[residue]
            ^ (control_slope & control)
            ^ PARITY[taps & (ideal(residue, phase) & 7)]
            ^ sign_at(residue + 4, phase)
            for residue in range(4)
        ]
        mismatch = first_nonzero(coarse_width, base, slopes, quadratic)
        actual_discrepancies = [
            slot
            for slot in range(length - 8)
            if feedback[slot]
            ^ (control_slope & control)
            ^ PARITY[taps & (ideal(slot, phase) & 7)]
            ^ sign_at(slot + 4, phase)
        ]
        assert mismatch == next(iter(actual_discrepancies), None)
        if mismatch is None:
            table.append(
                run(
                    16 * control + ideal(length - 8, phase),
                    feedback,
                    phase,
                    control_slope,
                    taps,
                    length - 8,
                )
            )
        else:
            table.append(toggle if control == sign_at(mismatch, phase) else fixed[control])
    return table


def test_random():
    rng = Random(52)
    for width in (2, 3, 4, 5):
        for _ in range(250):
            phase = rng.randrange(2)
            control_slope = rng.randrange(2)
            taps = rng.randrange(8)
            quadratic = [
                (1 << a) | (1 << b)
                for a, b in combinations(range(width), 2)
                if rng.randrange(2)
            ]
            global_slope = rng.randrange(1 << width)
            residue_direction = [rng.randrange(1 << width) for _ in range(2)]
            slopes = [
                global_slope
                ^ (residue_direction[0] if r & 1 else 0)
                ^ (residue_direction[1] if r & 2 else 0)
                for r in range(4)
            ]
            base = [rng.randrange(2) for _ in range(4)]
            feedback = [
                base[r]
                ^ (bin(slopes[r] & v).count("1") % 2)
                ^ (sum(v & monomial == monomial for monomial in quadratic) % 2)
                for v in range(1 << width)
                for r in range(4)
            ]
            expected = [
                run(x, feedback, phase, control_slope, taps) for x in range(WIDTH)
            ]
            actual = predicted_map(
                feedback, phase, control_slope, taps, width, slopes, quadratic
            )
            assert actual == expected
    print("1,000 quadratic feedback plateaus: all 32 outputs and ideal discrepancy addresses agree")


def test_examples():
    for width in range(3, 7):
        for high in range(1 << width):
            feedback = [
                bin(high & v).count("1") % 2
                for v in range(1 << width)
                for _ in range(4)
            ]
            image = {run(x, feedback, 0, 1, 2) for x in range(WIDTH)}
            assert len(image) == (4 if high == 0 else 3)
    outputs = []
    endings = []
    for high in range(2):
        feedback = [
            (high & (((v >> 1) ^ (v >> 2)) & 1)) ^ (((v >> 1) & 1) & (r >> 1))
            for v in range(8)
            for r in range(4)
        ]
        endings.append((feedback[:4], feedback[-8:]))
        outputs.append(run(16 + ideal(0, 0), feedback, 0, 1, 2))
    assert endings[0] == endings[1]
    assert outputs[0] != outputs[1]
    print("Carrier singleton exact at dimensions 3 to 6; identical edge samples give distinct outputs")


def test_doubles():
    width = 5
    image = set(range(WIDTH))
    changes = 0
    last_guard = None
    for high in range(64):
        guard = ((high >> 1) & 7) == 0
        if last_guard is not None and guard != last_guard:
            changes += 1
        last_guard = guard
        for v in range(1 << width):
            for residue in range(4):
                sign = (high & 1) ^ (residue >> 1)
                feedback = 0
                for i in range(1, width - 1):
                    feedback ^= ((high >> i) & 1) & (((v >> i) ^ (v >> (width - 1))) & 1)
                image = {state_update(x, sign, feedback, 0, 7) for x in image}
                assert len(image) >= 3
    print("64 plateaus with genuine doubles; {} carrier changes; rank never below three".format(changes))


if __name__ == "__main__":
    test_random()
    test_examples()
    test_doubles()
