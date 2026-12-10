"""Reproduce the signature sets for the synchronized promotion obstruction."""

from itertools import combinations, product


def signature(values):
    result = 0
    for position, mask in enumerate((3, 5, 6)):
        coefficient = 0
        for point, value in enumerate(values):
            if point & mask == point:
                coefficient ^= value
        result |= coefficient << (2 * position)
    return result


def keys(old_signature):
    out = set()
    for slope, offset, cuts in product(range(1, 8), (0, 1), combinations(range(1, 8), 3)):
        active = [x for x in range(8) if bin(slope & x).count("1") % 2 ^ offset]
        values = [sum(x >= cut for cut in cuts) for x in range(8)]
        cubic_coefficient = 0
        for value in values:
            cubic_coefficient ^= value
        if cubic_coefficient or [values[x] for x in active] != [0, 1, 2, 3]:
            continue
        out.add((slope, signature(values) ^ old_signature))
    return out


if __name__ == "__main__":
    copy, carry = keys(1), keys(32)
    print("Copy signatures", sorted(copy))
    print("Carry signatures", sorted(carry))
    for wrap in (0, 48):
        assert not (copy & {(slope, key ^ wrap) for slope, key in carry})
    print("Separated with either edge-clipping signature.")
