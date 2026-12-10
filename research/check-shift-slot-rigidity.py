#!/usr/bin/env python3
"""Check the two polarities and eight full-width saturated shift variants."""

from itertools import combinations_with_replacement


def nonlinear_part(values):
    coeffs = list(values)
    for bit in range((len(coeffs) - 1).bit_length()):
        for i in range(len(coeffs)):
            if i & (1 << bit):
                coeffs[i] ^= coeffs[i ^ (1 << bit)]
    return tuple(value for i, value in enumerate(coeffs) if bin(i).count("1") >= 2)


def projected_pair(original_bits, discarded):
    n = 1 << original_bits
    positive = tuple(min(2 * x, n - 1) >> discarded for x in range(n))
    negative = tuple(max(2 * x - (n - 1), 0) >> discarded for x in range(n))
    return {positive, negative}


def unprojected_variants(bits):
    n = 1 << bits
    half = n // 2
    top = n - 1

    def high_low(x):
        return (x & (half - 1)) // (half // 2)

    raw = (
        tuple(min(2 * x, top) for x in range(n)),
        tuple(2 * min(x, half - 1) for x in range(n)),
        tuple(min(2 * x + 1, top) for x in range(n)),
        tuple(
            2 * x + 1 - high_low(x) if x < half else n - 2 + high_low(x)
            for x in range(n)
        ),
    )
    return set(raw) | {tuple(top - y for y in reversed(row)) for row in raw}


def check_unprojected():
    for bits in range(3, 9):
        n = 1 << bits
        variants = unprojected_variants(bits)
        assert len(variants) == 8
        sig = nonlinear_part(tuple(min(2 * x, n - 1) for x in range(n)))
        for row in variants:
            assert list(row) == sorted(row)
            assert nonlinear_part(row) == sig
    sig = nonlinear_part(tuple(min(2 * x, 7) for x in range(8)))
    assert {
        row for row in combinations_with_replacement(range(8), 8)
        if nonlinear_part(row) == sig
    } == unprojected_variants(3)


def check_projected():
    for original, discarded in ((3, 1), (3, 2), (4, 1), (4, 2), (4, 3)):
        choices = projected_pair(original, discarded)
        sig = nonlinear_part(next(iter(choices)))
        assert {
            row for row in combinations_with_replacement(range(1 << (original - discarded)),
                                                        1 << original)
            if nonlinear_part(row) == sig
        } == choices


if __name__ == "__main__":
    check_unprojected()
    print("Exactly eight matching raw tables at width eight, all eight formulas through width 256.")
    check_projected()
    print("Exactly two matching projected tables for every positive drop at widths eight and sixteen.")
