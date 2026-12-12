from itertools import combinations


def parity(value):
    return bin(value).count("1") % 2


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


for bits in range(5):
    pairs = list(combinations(range(bits), 2))
    cube = range(1 << bits)
    most = 0
    high_rank = 0
    for selector in range(1 << len(pairs)):
        mixed = [pair for i, pair in enumerate(pairs) if (selector >> i) & 1]
        masks = [(1 << i) | (1 << j) for i, j in mixed]
        polar = [0] * bits
        for i, j in mixed:
            polar[i] |= 1 << j
            polar[j] |= 1 << i
        quadratic = [sum(t & mask == mask for mask in masks) % 2 for t in cube]
        valid_count = 0
        for slope in cube:
            values = [value ^ parity(t & slope) for t, value in enumerate(quadratic)]
            for constant in (0, 1):
                valid_count += all(
                    values[t] != constant or values[t + 1] != constant
                    for t in range(len(values) - 1)
                )
        if rank(polar) > 2:
            assert not valid_count
            high_rank += 1
        assert valid_count <= 4
        most = max(most, valid_count)
    print(f"{bits} bits: largest admissible family {most}; high-rank forms excluded {high_rank}")
