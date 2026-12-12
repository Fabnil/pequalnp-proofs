"""Finite audit of the valuation and active-prefix formula for scattered refresh."""
from bisect import bisect_left
from itertools import combinations, combinations_with_replacement, product


def degree_two(values):
    coefficients = list(values)
    for bit in range(len(values).bit_length() - 1):
        for i in range(len(values)):
            if i & (1 << bit):
                coefficients[i] ^= coefficients[i ^ (1 << bit)]
    return not any(value for i, value in enumerate(coefficients) if bin(i).count("1") > 2)


def delete(value, positions, width):
    result = 0
    for bit in reversed(range(width)):
        if bit not in positions:
            result = 2 * result + ((value >> bit) & 1)
    return result


def insert(value, pattern, positions, width):
    bits = []
    for bit in range(width):
        if bit in positions:
            bits.append((pattern >> bit) & 1)
        else:
            bits.append(value & 1)
            value >>= 1
    return sum(bit << index for index, bit in enumerate(bits))


def trailing_zeros(value):
    return (value & -value).bit_length() - 1


def verify(n, m, phi):
    checked = plateau = 0
    for frozen in combinations(range(n), n - m):
        positions = set(frozen)
        highest = max(positions)
        for choices in product((0, 1), repeat=len(positions)):
            pattern = sum(value << bit for bit, value in zip(frozen, choices))
            physical = [insert(value, pattern, positions, n) for value in phi]
            assert physical == sorted(physical)
            for z in range(1, 1 << n):
                j = trailing_zeros(z)
                if j >= highest:
                    continue
                inverse = bisect_left(physical, z)
                if inverse in (0, 1 << n):
                    continue
                mismatches = [e for e in positions if e > j and (pattern ^ z) >> e & 1]
                if mismatches:
                    assert trailing_zeros(inverse) >= max(mismatches) > j
                elif j in positions or sum(e > j for e in positions) >= 2:
                    assert trailing_zeros(inverse) > j
                else:
                    projected_threshold = delete(z, positions, n)
                    b = trailing_zeros(projected_threshold)
                    u = projected_threshold >> (b + 1)
                    active = [
                        prefix for prefix in range(1 << (n - j - 1))
                        if ((phi[prefix << (j + 1)] ^ phi[(prefix << (j + 1)) + (1 << j)]) >> b) & 1
                    ]
                    if active:
                        assert inverse == (active[u] << (j + 1)) + (1 << j)
                        plateau += 1
                    else:
                        assert trailing_zeros(inverse) > j
                checked += 1
    return checked, plateau


if __name__ == "__main__":
    checked = plateau = 0
    for n in (2, 3, 4):
        for m in range(1, n):
            for phi in combinations_with_replacement(range(1 << m), 1 << n):
                if not degree_two(phi):
                    continue
                count, active = verify(n, m, phi)
                checked += count
                plateau += active
    print(f"{checked} nonconstant cutoffs audited, including {plateau} active plateaus")
