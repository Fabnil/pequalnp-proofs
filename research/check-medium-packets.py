from itertools import product

BITS = (0, 1)


def letter(state, phase, feedback, coefficients):
    control, head, middle, low = (state >> i & 1 for i in (3, 2, 1, 0))
    control_coeff, first_tap, second_tap = coefficients
    opposite = 1 - phase
    if head == phase:
        appended = feedback ^ (control_coeff & control) ^ (first_tap & middle) ^ (second_tap & low)
        return 8 * control + 4 * middle + 2 * low + appended
    appended = feedback ^ (control_coeff & opposite) ^ ((first_tap ^ second_tap) & control)
    return 8 * opposite + 6 * control + appended


def clock(slot, homogeneous, slope, color):
    a, b, c = (slot >> i & 1 for i in range(3))
    return (color
            ^ (bin(slot & slope).count("1") & 1)
            ^ (a & b & (homogeneous & 1))
            ^ (a & c & (homogeneous >> 1 & 1))
            ^ (b & c & (homogeneous >> 2 & 1)))


def packet(coefficients, homogeneous, slope, phase, color, sign_pattern):
    values = tuple(range(16))
    for slot, flip in enumerate(sign_pattern):
        bit = clock(slot, homogeneous, slope, color)
        values = tuple(letter(x, phase ^ flip, bit, coefficients) for x in values)
    assert list(values) == sorted(values)
    return values


def check_pattern(name, sign_pattern):
    total_packets = 0
    total_ambiguous = 0
    total_bridges = 0
    for coefficients in product(BITS, repeat=3):
        for homogeneous in range(8):
            ambiguous = {}
            for slope, phase in product(range(8), BITS):
                letters = tuple(packet(coefficients, homogeneous, slope, phase, color, sign_pattern)
                                for color in BITS)
                ranks = tuple(len(set(f)) for f in letters)
                total_packets += 2
                assert max(ranks) <= 3, (coefficients, homogeneous, slope, phase, ranks)
                if ranks == (3, 3):
                    ambiguous[(slope, phase)] = letters
            total_ambiguous += len(ambiguous)
            assert len({slope for slope, _ in ambiguous}) <= 1, (coefficients, homogeneous, ambiguous)
            for first, second in product(ambiguous.values(), repeat=2):
                for first_color in BITS:
                    candidates = [len({second_color[x] for x in first[first_color]})
                                  for second_color in second]
                    assert candidates.count(3) <= 1, (coefficients, homogeneous, first, second, candidates)
                    total_bridges += 1
    print(f'{name}: {total_packets} ordered rank-at-most-three packets; '
          f'{total_ambiguous} ambiguous profiles; {total_bridges} deterministic bridge rows')


if __name__ == '__main__':
    check_pattern('Opposite four-slot runs', (0, 0, 0, 0, 1, 1, 1, 1))
    check_pattern('Two-slot blocks with a central double run', (0, 0, 1, 1, 1, 1, 0, 0))
