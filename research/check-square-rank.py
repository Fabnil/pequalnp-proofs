"""Exhaust ordinary maps at small dimensions and check their rank formulas."""
from itertools import product


def and_checks(x, y, w):
    return w * (1 - x), w * (1 - y), w + x * y - w * x - w * y


def evaluate(coefficients, value):
    parity = 0
    for monomial in coefficients:
        if monomial & value == monomial:
            parity ^= 1
    return parity


def check_system(n, system, exponent=2):
    k = len(system)
    low_bits = (exponent + 1) * k
    width = 1 << (n + low_bits)
    field_size = 1 << k
    field_mask = field_size - 1
    copy_mask = (1 << ((exponent - 1) * k)) - 1
    tests = [
        sum(evaluate(coefficients, a) << i
            for i, coefficients in enumerate(system))
        for a in range(1 << n)
    ]
    table = []
    for state in range(width):
        a = state >> low_bits
        z = (state >> (exponent * k)) & field_mask
        copied = (state >> (2 * k)) & copy_mask
        b = (state >> (2 * k - 1)) & 1
        result = (a << low_bits) | (tests[a] << (exponent * k)) | (copied << k) | (b * z)
        table.append(result)
    assert all(before <= after for before, after in zip(table, table[1:]))
    powered = table
    for _ in range(exponent - 1):
        powered = [table[next_state] for next_state in powered]
    stabilized = [table[next_state] for next_state in powered]
    assert len(set(table)) == (1 << n) * field_size ** (exponent - 2) * (2 * field_size - 1)
    assert len(set(powered)) == (1 << (n + 1)) - tests.count(0)
    assert len(set(stabilized)) == 1 << n
    assert all(table[state] == state for state in stabilized)


if __name__ == "__main__":
    for x, y, w in product((0, 1), repeat=3):
        and_values = and_checks(x, y, w)
        or_values = and_checks(1 - x, 1 - y, 1 - w)
        not_value = 1 - x - w + 2 * x * w
        assert all(value in (0, 1) for value in (*and_values, *or_values, not_value))
        assert (not any(and_values)) == (w == (x & y))
        assert (not any(or_values)) == (w == (x | y))
        assert (not not_value) == (w == 1 - x)
    print("Verified the integer-valued quadratic gate checks")
    monomials = [(), (0,), (1,), (2,), (3,), (0, 3), (2, 3), (0, 1, 2, 3)]
    for system in product(monomials, repeat=2):
        check_system(2, system)
    check_system(3, ((0, 3), (1, 2, 6), (3, 5, 6)))
    print("Verified the square formula for 65 quadratic systems")
    for exponent in range(3, 6):
        check_system(2, ((0, 3), (1, 2, 3)), exponent=exponent)
    print("Verified the delayed formula at exponents three, four and five")
