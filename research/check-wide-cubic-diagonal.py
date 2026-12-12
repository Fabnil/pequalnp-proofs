"""Enumerate the four-bit row pairs on the complementary clocks of a cubic decoder."""

from itertools import product

from local_rigidity import (
    QUADRATICS,
    monotone,
    monotone_on_ties,
    normal,
    pair_masks,
    quadratic_rows,
    truth_mask,
)


def pairs_with_sum(by_quadratic, expected_sum, modulus):
    for first, rows in by_quadratic.items():
        second = tuple(
            normal(expected_sum.get(term, 0) - coefficient, modulus)
            for term, coefficient in zip(QUADRATICS, first)
        )
        yield from product(rows, by_quadratic.get(second, ()))


def check_three_row_prefix(by_quadratic, modulus):
    prefixes = [((0,) * 16, (0,) * 16, (), ())]
    counts = []
    for expected_sum in ({}, {12: -1, 10: -1}, {12: -1, 10: 1, 9: -1}):
        row_pairs = list(pairs_with_sum(by_quadratic, expected_sum, modulus))
        extended = []
        for first, second, masks_a, masks_b in prefixes:
            for row_a, row_b in row_pairs:
                next_a = tuple(2 * x + y for x, y in zip(first, row_a))
                next_b = tuple(2 * x + y for x, y in zip(second, row_b))
                if monotone(next_a) and monotone(next_b):
                    extended.append((
                        next_a, next_b,
                        masks_a + (truth_mask(row_a),),
                        masks_b + (truth_mask(row_b),),
                    ))
        prefixes = extended
        counts.append(len(prefixes))
    left = (0xFFF0, 0xFFCC, 0xFFAA)
    right = (0xF000, 0x0F00, 0xCCF0)
    assert counts == [11, 6, 2]
    assert {entry[2:] for entry in prefixes} == {(left, right), (right, left)}
    return counts


def check_interior(by_quadratic, modulus):
    # Variables in decreasing significance are H, s, u, v.
    expected_sum = {12: -1, 10: 1, 9: -1}
    candidates = [
        (left, right)
        for left, right in pairs_with_sum(by_quadratic, expected_sum, modulus)
        if monotone(left[8:]) and monotone(right[:8])
        and monotone_on_ties(left, 0, 8, 2)
        and monotone_on_ties(right, 8, 16, 4)
    ]
    assert pair_masks(candidates) == {(0x00AA, 0xCCF0), (0xFFAA, 0xCCF0)}
    return len(candidates)


def main():
    for modulus, description in ((3, "characteristic three"), (5, "characteristic five"),
                                 (None, "integer")):
        rows, by_quadratic = quadratic_rows(modulus)
        prefix_counts = check_three_row_prefix(by_quadratic, modulus)
        interior_count = check_interior(by_quadratic, modulus)
        print(f"{description}: {len(rows)} rows, prefixes {prefix_counts}, "
              f"{interior_count} interior candidates")


if __name__ == "__main__":
    main()
