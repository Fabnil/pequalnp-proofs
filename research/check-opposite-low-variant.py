from itertools import product
from runpy import run_path
from pathlib import Path

base = run_path(str(Path(__file__).resolve().parent / 'check-affine-flag-scanner.py'))
reverse_bits = base['reverse_bits']
compose = base['compose']


def table(g, h, z, flag, q):
    if not g:
        return (0, 2, 2, 2, 2, 4)
    if flag:
        if q:
            return (0, 4, 4, 4, 4, 4)
        return (0, 1, 1, 2, 4, 4) if z else (0, 2, 3, 4, 4, 4)
    if h:
        return (0, 0, 2, 2, 4, 4)
    return (0, 2, 2, 2 if q else 4, 4, 4)


def candidate(size, first, second, dummy_pass):
    n = 1 << size
    mask = first ^ (first << 1)
    result = table(0, 0, 0, 0, 0)
    for x, noise, h, y in product(range(n), range(2), range(2), range(n)):
        relation = reverse_bits(x, size) ^ second ^ y
        flag = relation == 0 and h == 0
        color = dummy_pass ^ (bin(mask & relation).count('1') & 1)
        result = compose(table(1, h, noise, flag, color), result)
    return result


def main():
    for g, h, z, q in product(range(2), repeat=4):
        for flag in range(1 + (g and not h)):
            f = table(g, h, z, flag, q)
            assert tuple(sorted(f)) == f
            expected = {0, 2, 4} if not flag else ({0, 4} if q else {0, 2, 4, 1 if z else 3})
            assert set(f) == expected
    checked = 0
    for size in range(1, 5):
        for first, second in product(range(1 << size), repeat=2):
            normal = candidate(size, first, second, 0)
            dummy = candidate(size, first, second, 1)
            winning = first | second == (1 << size) - 1
            assert normal[2] == (0 if winning else 4)
            assert dummy[2] == 4 and dummy[0] == 0 and normal[0] == 0
            assert compose(dummy, normal)[2] == (0 if winning else 4)
            checked += 1
    print(f'Checked {checked} test-value pairs; exact common image and opposite-low carrier ranks.')


if __name__ == '__main__':
    main()
