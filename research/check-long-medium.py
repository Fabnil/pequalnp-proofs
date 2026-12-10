"""Evaluate the raw images in the long-medium complementary lemma."""

from random import Random


def parity(x):
    return bin(x).count("1") % 2


def packet(width, run_length, phase, taps, word):
    queue_size = 1 << width
    half = queue_size // 2
    states = list(range(2 * queue_size))
    check_parity = [parity(taps & upper) for upper in range(queue_size)]
    for slot, scalar in enumerate(word):
        sign = phase ^ int(slot >= run_length)
        next_states = []
        for state in states:
            control, queue = divmod(state, queue_size)
            if queue >> (width - 1) == sign:
                upper = half * control + queue % half
            else:
                upper = half * (1 - sign) + (half - 1) * control
            next_states.append(2 * upper + (scalar ^ check_parity[upper]))
        states = next_states
        if slot == run_length:
            first_flip_rank = len(set(states))
    assert states == sorted(states)
    return states, first_flip_rank


def check_pair(width, run_length, phase, taps, word):
    assert width < run_length < 2 * width
    first, first_flip = packet(width, run_length, phase, taps, word)
    second, second_flip = packet(width, run_length, phase, taps, [1 ^ bit for bit in word])
    prefix_ranks = sorted((first_flip, second_flip))
    assert prefix_ranks[1] <= 4
    assert prefix_ranks[1] != 4 or prefix_ranks[0] <= 2
    return first, second


def sample_general_case():
    generator = Random(6104)
    samples = 0
    for width in (3, 5, 6, 7, 9, 10, 11):
        for run_length in sorted({width + 1, (3 * width) // 2, 2 * width - 1}):
            for phase in (0, 1):
                taps = generator.randrange(1 << width)
                word = [generator.randrange(2) for _ in range(2 * run_length)]
                check_pair(width, run_length, phase, taps, word)
                samples += 1
    print("Checked raw complementary ranks at the first sign flip for {} deterministic samples".format(samples))


def main():
    word_42 = [((t >> 3) ^ (t >> 4) ^ ((t >> 1) & (t >> 2))) & 1 for t in range(32)]
    word_33 = [((t >> 4) ^ ((t >> 2) & (t >> 3))) & 1 for t in range(32)]
    images_42 = ((1, 3, 771, 899), (0, 1020))
    images_33 = ((0, 1008, 2032), (1, 15, 911))
    for word, expected, names in ((word_42, images_42, "4 and 2"), (word_33, images_33, "3 and 3")):
        maps = check_pair(10, 16, 0, 0, word)
        observations = tuple(tuple(sorted(set(mapping))) for mapping in maps)
        assert observations == expected
        print("Exact rank-pair {} images: {}".format(names, observations))
        if names == "3 and 3":
            assert all(mapping[x] == x for mapping, image in zip(maps, expected) for x in image)
            print("Both rank-three packets fix their complete images")
    sample_general_case()


if __name__ == "__main__":
    main()
