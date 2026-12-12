from collections import Counter
from itertools import product


def step(state, sign, offset, coefficients):
    control, head, x, y, z = ((state >> i) & 1 for i in (4, 3, 2, 1, 0))
    control_coeff, l1, l2, l3 = coefficients
    if head == sign:
        feedback = offset ^ (control_coeff & control) ^ (l1 & x) ^ (l2 & y) ^ (l3 & z)
        return 16 * control + 8 * x + 4 * y + 2 * z + feedback
    opposite = sign ^ 1
    feedback = offset ^ (control_coeff & opposite) ^ ((l1 ^ l2 ^ l3) & control)
    return 16 * opposite + 14 * control + feedback


def packet(coefficients, phase, offsets):
    word = tuple(range(32))
    for t, flip in enumerate((0, 0, 1, 1, 1, 1, 0, 0)):
        word = tuple(step(x, phase ^ flip, offsets[t], coefficients) for x in word)
    return word


def main():
    counts = Counter()
    for coefficients in product((0, 1), repeat=4):
        control_coeff, l1, l2, l3 = coefficients
        total = l1 ^ l2 ^ l3
        for e, offsets in product((0, 1), product((0, 1), repeat=8)):
            f = 1 ^ e
            maps = packet(coefficients, e, offsets), packet(coefficients, e, tuple(1 ^ b for b in offsets))
            assert all(list(table) == sorted(table) for table in maps)
            ranks = tuple(len(set(table)) for table in maps)
            assert max(ranks) <= 4 and (ranks[0] < 4 or ranks[1] <= 2)
            d = offsets[1] ^ (control_coeff & f) ^ (total & f)
            c = offsets[2] ^ (control_coeff & e) ^ (total & f)
            assert ranks[0] < 4 or (d == f and c == e)
            assert d == f or c == e or ranks[0] <= 2
            counts[ranks] += 1
    print(f'Checked {sum(counts.values())} ordered packets and their complementary pairs.')
    for pair, count in sorted(counts.items()):
        print(f'ranks {pair}: {count}')


if __name__ == '__main__':
    main()
