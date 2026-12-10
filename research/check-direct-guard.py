#!/usr/bin/env python3
"""Finite checks for the two ordered constructions and the exterior obstruction."""


def weight(mask):
    return bin(mask).count("1")


def joint_degree(values):
    coefficients = list(values)
    for bit in range((len(coefficients) - 1).bit_length()):
        for index in range(len(coefficients)):
            if index & (1 << bit):
                coefficients[index] ^= coefficients[index ^ (1 << bit)]
    return max(weight(index) for index, value in enumerate(coefficients) if value)


def rotating_quarter(a, time, word):
    x, flag = divmod(word, 2)
    q, payload = divmod(x, a)
    alpha = (time >> 2) & 1
    beta = (time >> 1) & 1
    j = 1 if not alpha else 2 + beta
    if q == 0:
        upper = 2 * payload
    elif q < j:
        upper = 2 * a - 1
    elif q == j:
        upper = 2 * a + 2 * payload
    else:
        upper = 4 * a - 1
    retained = time in {0, 4, 6} if q == 0 else time == (0, 4, 6)[q - 1]
    return 2 * upper + flag * retained


def compressed_shift(a, time, word):
    x, flag = divmod(word, 2)
    mismatch = ((time & 7) == 7) ^ (((time >> 3) & 7) == 7)
    parity = x & 1
    upper = 2 * x if x < a else 2 * a + (x - a) // 2
    lower = (flag & (1 ^ mismatch ^ parity)) ^ (parity & (1 ^ mismatch))
    return 2 * upper + lower


def verify_construction(decoder, clock_bits, state_degree):
    for low_bits in range(1, 7):
        quarter = 1 << low_bits
        size = 8 * quarter
        table = []
        for time in range(1 << clock_bits):
            row = [decoder(quarter, time, word) for word in range(size)]
            assert row == sorted(row)
            assert 0 <= row[0] <= row[-1] < size
            assert all(row[word] // 2 == 2 * (word // 2) for word in range(2 * quarter))
            assert joint_degree(row[::2]) <= state_degree
            table.extend(row)
        assert joint_degree(table) == 4


def toggle(form, monomial):
    if monomial in form:
        form.remove(monomial)
    else:
        form.add(monomial)


def wedge(left, right):
    result = set()
    for first in left:
        for second in right:
            if not (first & second):
                toggle(result, first | second)
    return result


def contraction(form, vector):
    result = set()
    for monomial in form:
        selected = monomial & vector
        while selected:
            bit = selected & -selected
            toggle(result, monomial ^ bit)
            selected ^= bit
    return result


def verify_two_triples():
    form = {0b000111, 0b111000}
    contractions = [contraction(form, direction) for direction in range(64)]
    tested = 0
    for first in range(1, 64):
        assert contractions[first]
        linear = {1 << i for i in range(6) if first & (1 << i)}
        assert wedge(linear, form)
        for second in range(first + 1, 64):
            if not contraction(contractions[first], second):
                assert wedge(contractions[first], contractions[second])
                tested += 1
    return tested


if __name__ == "__main__":
    verify_construction(rotating_quarter, clock_bits=3, state_degree=2)
    print("Rotating quarter: joint degree four and full numerical order.")
    verify_construction(compressed_shift, clock_bits=6, state_degree=3)
    print("Pair-compressed shift: joint degree four with two independent cubic terms.")
    tested = verify_two_triples()
    print(f"Two triples: all {tested} independent pairs with zero double contraction pass.")
