"""Check the finite four-bit row classifications used in the phase rigidity proof."""

from collections import defaultdict
from itertools import combinations, product

FIELD_BITS = (1, 2, 4, 8)
QUADRATICS = tuple(a | b for a, b in combinations(FIELD_BITS, 2))
MONOMIALS = (0, *FIELD_BITS, *QUADRATICS)
SUBSETS = {
    value: tuple(term for term in MONOMIALS if term & value == term)
    for value in range(16)
}

TOP_DIFF = {12: 2}
SECOND_DIFF = {12: -1, 10: 1}
INTERIOR_DIFF = {12: -1, 10: 1, 9: 1}

EXPECTED_PREFIXES = {
    ((0xFFF0, 0xFFCC, 0xFFAA), (0xF000, 0x0F00, 0xCCF0)),
    ((0xFFF0, 0xFF0F, 0xF0CC), (0xF000, 0xCC00, 0xAA00)),
}
EXPECTED_ROWS = {
    "ordinary": {
        (0x00AA, 0xCCF0), (0xFFAA, 0xCCF0),
        (0xF0AA, 0xCC00), (0xF0AA, 0xCCFF),
    },
    "reflected": {
        (0x00CC, 0xAAF0), (0xFFCC, 0xAAF0),
        (0xF0CC, 0xAA00), (0xF0CC, 0xAAFF),
    },
}
EXPECTED_SEAM = {
    "ordinary": {(0xFFAA, 0xCCF0)},
    "reflected": {(0xF0CC, 0xAA00)},
}
EXPECTED_SAME_COEFFICIENTS = {
    "ordinary": {(0x00AA, 0xCCF0), (0xFFAA, 0xCCF0)},
    "reflected": {(0xF0CC, 0xAA00), (0xF0CC, 0xAAFF)},
}


def normal(value, modulus):
    return value if modulus is None else value % modulus


def quadratic_rows(modulus):
    coefficients = {}
    by_quadratic = defaultdict(list)
    for values in product((0, 1), repeat=len(MONOMIALS)):
        polynomial = {}
        for term, value in zip(MONOMIALS, values):
            lower = sum(polynomial[subterm] for subterm in SUBSETS[term] if subterm != term)
            polynomial[term] = normal(value - lower, modulus)
        row = tuple(
            normal(sum(polynomial[term] for term in SUBSETS[value]), modulus)
            for value in range(16)
        )
        if any(value not in (0, 1) for value in row):
            continue
        homogeneous = tuple(polynomial[term] for term in QUADRATICS)
        by_quadratic[homogeneous].append(row)
        coefficients[row] = homogeneous
    return coefficients, by_quadratic


def iter_pairs(by_quadratic, difference, modulus):
    for left_homogeneous, left_rows in by_quadratic.items():
        right_homogeneous = tuple(
            normal(left + difference.get(term, 0), modulus)
            for left, term in zip(left_homogeneous, QUADRATICS)
        )
        yield from product(left_rows, by_quadratic.get(right_homogeneous, ()))


def monotone(row):
    return all(a <= b for a, b in zip(row, row[1:]))


def monotone_on_ties(row, first, last, size):
    return all(monotone(row[start:start + size]) for start in range(first, last, size))


def truth_mask(row):
    return sum(value << index for index, value in enumerate(row))


def pair_masks(pairs):
    return {(truth_mask(left), truth_mask(right)) for left, right in pairs}


def show_pairs(pairs):
    return " ".join(f"({left:04x},{right:04x})" for left, right in sorted(pairs))


def check_prefixes(by_quadratic, modulus):
    zeros = (0,) * 16
    prefixes = [(zeros, zeros, (), ())]
    sizes = []
    for difference in (TOP_DIFF, SECOND_DIFF, INTERIOR_DIFF):
        candidates = []
        for left, right in iter_pairs(by_quadratic, difference, modulus):
            for left_prefix, right_prefix, left_masks, right_masks in prefixes:
                next_left = tuple(2 * a + b for a, b in zip(left_prefix, left))
                next_right = tuple(2 * a + b for a, b in zip(right_prefix, right))
                if monotone(next_left) and monotone(next_right):
                    candidates.append((
                        next_left, next_right,
                        (*left_masks, truth_mask(left)),
                        (*right_masks, truth_mask(right)),
                    ))
        prefixes = candidates
        sizes.append(len(prefixes))
    assert {entry[2:] for entry in prefixes} == EXPECTED_PREFIXES
    assert sizes == [7 if modulus == 3 else 1, 6, 2]
    return sizes


def check_interior(coefficients, by_quadratic, modulus, mode):
    left_tie_size = 2 if mode == "ordinary" else 4
    right_tie_size = 4 if mode == "ordinary" else 2
    candidates = [
        (left, right)
        for left, right in iter_pairs(by_quadratic, INTERIOR_DIFF, modulus)
        if monotone(left[8:]) and monotone(right[:8])
        and monotone_on_ties(left, 0, 8, left_tie_size)
        and monotone_on_ties(right, 8, 16, right_tie_size)
    ]
    survivors = [
        (left, right)
        for left, right in candidates
        if (left[7] <= left[8] if mode == "ordinary" else right[7] <= right[8])
    ]
    same_coefficients = [
        (left, right)
        for left, right in candidates
        if any(
            coefficients[left] == coefficients[good_left]
            and coefficients[right] == coefficients[good_right]
            for good_left, good_right in survivors
        )
    ]
    assert pair_masks(candidates) == EXPECTED_ROWS[mode]
    assert pair_masks(survivors) == EXPECTED_SEAM[mode]
    assert pair_masks(same_coefficients) == EXPECTED_SAME_COEFFICIENTS[mode]
    print(f"{mode} pairs {show_pairs(pair_masks(candidates))}")
    print(f"{mode} seam {show_pairs(pair_masks(survivors))}")


def upper_step(quarter, value, ordinary_left, reflected, incoming):
    if ordinary_left and not reflected:
        return min(2 * value + incoming, 4 * quarter - 1)
    if ordinary_left and reflected:
        if value < 2 * quarter:
            return value + quarter
        return 2 * quarter + value // 2
    if reflected:
        if value < 2 * quarter:
            return 0
        return 2 * (value - 2 * quarter) + incoming
    if value < 2 * quarter:
        return value // 2
    return value - quarter


def check_sweep_positions():
    count = 0
    for slots in (8, 16, 32):
        quarter = 1 << (slots - 1)
        phase_bit = slots.bit_length() - 1
        address_bits = phase_bit + 4
        for prep_bit in (None, *range(address_bits)):
            if prep_bit == phase_bit:
                continue
            for first_left, first_reflected in product((False, True), repeat=2):
                low = high = 0
                for address in range(1 << address_bits):
                    left = bool(address >> phase_bit & 1) != first_left
                    reflected = first_reflected
                    if prep_bit is not None:
                        reflected ^= bool(address >> prep_bit & 1)
                    low = upper_step(quarter, low, left, reflected, 0)
                    high = upper_step(quarter, high, left, reflected, 1)
                    if not left and (address + 1) % slots == 0:
                        assert not low <= 1 <= high
                        count += 1
    print(f"{count} complete right exits exclude upper word one for all incoming carries")


def main():
    for modulus, description in ((3, "characteristic 3"), (5, "characteristic 5"), (None, "integer")):
        coefficients, by_quadratic = quadratic_rows(modulus)
        assert len(coefficients) == (334 if modulus == 3 else 222)
        sizes = check_prefixes(by_quadratic, modulus)
        print(f"{description}, {len(coefficients)} rows, prefix counts {sizes}")
        for mode in ("ordinary", "reflected"):
            check_interior(coefficients, by_quadratic, modulus, mode)
    check_sweep_positions()


if __name__ == "__main__":
    main()
