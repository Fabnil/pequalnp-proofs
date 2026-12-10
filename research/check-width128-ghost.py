"""Detect new ordinal bridges introduced by one ideal width-128 plateau."""
from collections import Counter
from functools import lru_cache
from itertools import product

WIDTH = 128
PLATEAU_LENGTH = 64
PARITY = tuple(bin(value).count("1") % 2 for value in range(64))


@lru_cache(None)
def letter(taps, phase, feedback):
    control_tap = taps >> 5
    upper_taps = taps & 31
    counterphase = 1 ^ phase
    output = []
    for state in range(WIDTH):
        control, queue = divmod(state, 64)
        if queue >> 5 == phase:
            queue_upper = queue & 31
            new_control = control
        else:
            queue_upper = 31 * control
            new_control = counterphase
        suffix = feedback ^ (control_tap & new_control) ^ PARITY[upper_taps & queue_upper]
        output.append(64 * new_control + 2 * queue_upper + suffix)
    assert output == sorted(output)
    return tuple(output)


def sign(raw, phase):
    return phase ^ ((raw >> 2) & 1)


def compose(after, before):
    return tuple(after[point] for point in before)


def ideal_label(taps, phase, control):
    control_tap = taps >> 5
    upper_taps = taps & 31
    bits = []
    for residue in range(8):
        upper = sum(sign(residue + shift, phase) << (5 - shift) for shift in range(1, 6))
        bits.append(sign(residue + 6, phase) ^ (control_tap & control) ^ PARITY[upper_taps & upper])
    slope = sum((bits[0] ^ bits[1 << bit]) << bit for bit in range(3))
    if [bits[0] ^ PARITY[slope & residue] for residue in range(8)] != bits:
        return None
    return 2 * slope + bits[0]


@lru_cache(None)
def plateau(taps, phase, label, amplitude):
    word = tuple(range(WIDTH))
    for slot in range(PLATEAU_LENGTH):
        scalar = (label & 1) ^ PARITY[(label >> 1) & slot] ^ PARITY[amplitude & (slot >> 3)]
        word = compose(letter(taps, sign(slot, phase), scalar), word)
    return word


@lru_cache(None)
def image(table):
    return tuple(sorted(set(table)))


def type_of(after, before):
    target = image(after)
    return tuple(target.index(after[point]) for point in image(before))


def trace(taps, phases, labels, flags, initial):
    result = []
    state = initial
    for phase, label, flag in zip(phases, labels, flags):
        amplitude = 0 if flag else 3
        state = plateau(taps, phase, label, amplitude)[state]
        result.append(state)
    return tuple(result)


def main():
    counts = Counter()
    first = {}
    for taps, initial_phase, exit_flip in product(range(64), range(2), range(2)):
        centre_phase = initial_phase ^ 1
        exit_phase = centre_phase ^ exit_flip
        labels = {ideal_label(taps, centre_phase, control) for control in range(2)} - {None}
        for centre_label in labels:
            virtual = plateau(taps, centre_phase, centre_label, 3)
            ghost = plateau(taps, centre_phase, centre_label, 0)
            assert len(image(virtual)) == 3
            assert len(image(ghost)) in (4, 5)
            for left_label, right_label in product(range(16), repeat=2):
                left = plateau(taps, initial_phase, left_label, 3)
                right = plateau(taps, exit_phase, right_label, 3)
                if type_of(virtual, left) != (0, 1, 2) or type_of(right, virtual) != (0, 1, 2):
                    continue
                actual = tuple(image(right).index(right[ghost[point]]) for point in image(left))
                counts[(exit_flip, actual)] += 1
                record = (taps, (initial_phase, centre_phase, exit_phase),
                          (left_label, centre_label, right_label))
                first.setdefault((exit_flip, actual), record)
    print("Virtual bridges both identity", dict(sorted(counts.items())))
    for key, record in sorted(first.items()):
        if key[1] == (0, 1, 2):
            continue
        taps, phases, labels = record
        input_image = image(plateau(taps, phases[0], labels[0], 3))
        print("Counterexample:", key, "taps/phases/labels:", record)
        for point in input_image:
            print(point, trace(taps, phases[1:], labels[1:], (False, False), point),
                  trace(taps, phases[1:], labels[1:], (True, False), point))


if __name__ == "__main__":
    main()
