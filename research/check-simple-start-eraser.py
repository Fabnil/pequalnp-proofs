from itertools import product


def eraser_phases(table, u, v):
    def mark(value):
        if value < 0:
            return value
        if value >= 12:
            return value + 8
        group, tail = divmod(value, 3)
        return 5 * group + tail + 1 - table[group]

    return (
        lambda value: value + 3 * u,
        lambda value: value + 6 * v,
        mark,
        lambda value: value - 10 * v,
        lambda value: value - 5 * u,
        lambda value: value - 1,
    )


def copy_word(word, pivots):
    result = 0
    for source, target in enumerate(pivots):
        if (word >> source) & 1:
            result |= 1 << target
    return result


def check():
    checked_phases = 0
    checked_traces = 0
    for table in product(range(2), repeat=4):
        for u, v in product(range(2), repeat=2):
            raw_words = [0, 1, 2, 3]
            actual = 1 << table[u + 2 * v]
            width = 2
            offset = 0
            for phase in eraser_phases(table, u, v):
                pivots = [phase(i - offset) + offset + 10 for i in range(width)]
                assert all(0 <= pivot < width + 20 for pivot in pivots)
                assert all(left < right for left, right in zip(pivots, pivots[1:]))
                raw_words = [copy_word(word, pivots) for word in raw_words]
                actual = copy_word(actual, pivots)
                assert raw_words[0] == 0
                assert all(left < right for left, right in zip(raw_words, raw_words[1:]))
                width += 20
                offset += 10
                checked_phases += 1
            assert width == 122
            assert actual == 1 << 60
            checked_traces += 1
    print("checked every possible local gate truth table and actual operand pair")
    print("cleaned enabled traces:", checked_traces)
    print("raw pivot phases ordered and in bounds:", checked_phases)


if __name__ == "__main__":
    check()
