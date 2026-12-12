def left(x, scratch, m):
    return min(2 * x + scratch, 8 * m * m - 1)


def right(x, m):
    v, rest = divmod(x, 2 * m)
    b, tail = divmod(rest, m)
    a = v % 2
    if v < 2 * m:
        return 2 * m * (v // 2) + m * (a & b) + (m // 2) * (a ^ b) + (1 - b) * (tail // 2)
    return 2 * m * (v - m) + m * (a | b) + (m // 2) * b + (1 - b) * (tail // 2)


def run_packet(x, scratch_word, p, m):
    for bit in scratch_word:
        x = left(x, bit, m)
    for _ in range(p):
        x = right(x, m)
    return x


def degree(values):
    values = values[:]
    for i in range(len(values).bit_length() - 1):
        mask = 1 << i
        for x in range(len(values)):
            if x & mask:
                values[x] ^= values[x ^ mask]
    return max(sum(1 for bit in bin(x) if bit == "1") for x, value in enumerate(values) if value)


for p in (2, 4):
    m = 1 << (p - 1)
    n = 8 * m * m
    left_table = [left(x // 2, x % 2, m) for x in range(2 * n)]
    right_table = [right(x // 2, m) for x in range(2 * n)]
    assert all(xs == sorted(xs) for xs in (left_table, right_table))
    assert degree(left_table + right_table) == 3
    for w in range(m):
        x = 2 * m + w
        for tail in range(1 << p):
            bits = [(tail >> i) & 1 for i in reversed(range(p))]
            increment = (x % 2) | bits[0]
            if w + increment < m:
                assert run_packet(x, bits, p, m) == x + increment
    print(f"p={p}: full-chain order, joint degree, and every in-range compact packet")
