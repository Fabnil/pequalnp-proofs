from itertools import product


def reverse_bits(x, size):
    result = 0
    for i in range(size):
        result = (result << 1) | (x >> i & 1)
    return result


def scan_table(phase, overflow, flag, q):
    if not phase:
        return (0, 2, 2, 2, 2)
    if overflow:
        return (0, 0, 2, 2, 4)
    buffer = (1 if q else 3) if flag else 2
    return (0, buffer, buffer, buffer if q else 4, 4)


def compose(later, earlier):
    return tuple(later[n] for n in earlier)


def check_candidate(size, first, second):
    count = 1 << size
    target = reverse_bits(second ^ (count - 1), size)
    coefficient_mask = first ^ (first << 1)
    table = scan_table(0, 0, 0, 0)
    previous = None
    bad = set()
    sentinels = []
    for x, noise, overflow, y in product(range(count), range(2), range(2), range(count)):
        flag = x == reverse_bits(second ^ y, size)
        color = noise ^ (bin(y & coefficient_mask).count('1') & 1)
        next_table = scan_table(1, overflow, flag, color)
        if previous is not None:
            old_x, old_overflow, old_flag, old_color, old_y = previous
            if not old_overflow and old_flag:
                if overflow and old_color:
                    sentinels.append((x, noise, y))
                if not overflow and not old_color and not color and old_x < target:
                    j = 0
                    while old_y >> j & 1:
                        j += 1
                    assert j < size
                    bad.add(j)
        previous = (x, overflow, flag, color, y)
        table = compose(next_table, table)
    assert bad == {j for j in range(size) if not ((first | second) >> j & 1)}
    assert len(sentinels) == 1 and sentinels[0][0] == target and sentinels[0][2] == 0
    assert table[0] == 0 and table[2] == (4 if bad else 0)
    router = (2, 2, 2, 2, 4)
    reflection = (4, 3, 2, 1, 0)
    suffix = compose(compose(reflection, compose(table, reflection)), router)
    assert suffix[table[2]] == 4
    assert suffix[0] == (0 if bad else 4)


def main():
    for label in product(range(2), repeat=4):
        table = scan_table(*label)
        assert tuple(sorted(table)) == table and len(set(table)) <= 3
    instances = 0
    for size in range(1, 5):
        for first, second in product(range(1 << size), repeat=2):
            check_candidate(size, first, second)
            instances += 1
    print('Checked all 16 local labels for order and rank at most three.')
    print(f'Checked {instances} pairs of affine test-value strings through length four,')
    print('including exact pre-sentinel bad carries and safe reflected forced labels.')


if __name__ == '__main__':
    main()
