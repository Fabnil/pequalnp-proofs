"""Finite checks for the endpoint and gap decompositions of the binary-clock proof."""

from itertools import combinations, product
from random import Random


def runs(word):
    start = 0
    for end in range(1, len(word) + 1):
        if end == len(word) or word[start] != word[end]:
            yield start, end
            start = end


def verify_boundary_offsets():
    rng = Random(223166)
    checked = 0
    for width in range(2, 10):
        monomials = [0, *(1 << i for i in range(width))]
        monomials.extend((1 << i) | (1 << j)
                         for i, j in combinations(range(width), 2))
        for _ in range(128):
            terms = [mask for mask in monomials if rng.randrange(2)]
            word = tuple(sum((value & mask) == mask for mask in terms) % 2
                         for value in range(1 << width))
            for start, end in runs(word):
                length = end - start
                if start == 0 or end == len(word) or length < 2:
                    continue
                block = 1 << (length.bit_length() - 2)
                delta = end // block - start // block
                assert 1 <= delta <= 4
                if start % block:
                    low_mismatch = (start - 1) % block
                    assert bin((block - 1) ^ low_mismatch).count("1") <= 2
                assert bin(end % block).count("1") <= 2
                checked += 1
    return checked


def verify_gap_shapes():
    checked = 0
    for allowed_size in range(3):
        for allowed_tuple in combinations(tuple(product(range(2), repeat=2)), allowed_size):
            allowed = set(allowed_tuple)
            for length in range(3, 10):
                for word in product(range(2), repeat=length):
                    events = [index for index in range(1, length)
                              if (word[index - 1], word[index]) not in allowed]
                    for left, right in zip(events, events[1:]):
                        if right <= left + 1:
                            continue
                        if all(x == y for x, y in allowed):
                            assert (left, right) in runs(word)
                        elif allowed == {(0, 1), (1, 0)}:
                            normalized = tuple(bit ^ (index % 2)
                                               for index, bit in enumerate(word))
                            assert (left, right) in runs(normalized)
                        elif len(allowed) == 2:
                            rows = {x for x, _ in allowed}
                            cols = {y for _, y in allowed}
                            if len(rows) == 1:
                                assert (left, right - 1) in runs(word)
                            else:
                                assert len(cols) == 1
                                assert (left + 1, right) in runs(word)
                        else:
                            assert right == left + 2
                        checked += 1
    return checked


if __name__ == "__main__":
    print(f"{verify_boundary_offsets()} internal quadratic runs passed the offset audit")
    print(f"{verify_gap_shapes()} event gaps passed the finite adjacency-shape audit")
