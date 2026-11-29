"""Generate shared signals to test before a monotone matching formula."""

import argparse
from functools import lru_cache
from itertools import combinations, permutations

from formula_catalog import enumerate_formulas


POSITIVE = (84, 98, 140, 161, 266, 273)
NEGATIVE = (79, 121, 151, 186, 295, 316)


def permutations_of_edges():
    for rows in permutations(range(3)):
        for columns in permutations(range(3)):
            relabel = tuple(3 * rows[i] + columns[j] for i in range(3) for j in range(3))
            yield relabel + (9,)
            yield tuple(3 * (edge % 3) + edge // 3 for edge in relabel) + (9,)


def relabel_pair(pair, permutation):
    a, b = pair
    return tuple(sorted((permutation[a], permutation[b])))


def prefixes():
    group = list(permutations_of_edges())
    yield []
    for first in combinations(range(9), 2):
        if first != min(relabel_pair(first, perm) for perm in group):
            continue
        stabilizer = [perm for perm in group if relabel_pair(first, perm) == first]
        for first_op in ("a", "o"):
            one = [(first_op, *first)]
            yield one
            for second in combinations(range(10), 2):
                if second != min(relabel_pair(second, perm) for perm in stabilizer):
                    continue
                for second_op in ("a", "o"):
                    yield one + [(second_op, *second)]


def auxiliary_signatures():
    samples = POSITIVE + NEGATIVE
    sources = [sum(1 << i for i, graph in enumerate(samples) if graph & (1 << wire))
               for wire in range(9)]
    formulas = enumerate_formulas(sources, len(samples), 13, allow_not=False)

    @lru_cache(maxsize=None)
    def size(signature):
        op, left, right = formulas[signature]
        if op == "input":
            return 0
        return 1 + size(left) + size(right)

    for signature in sorted(formulas):
        yield signature, size(signature)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--signatures", action="store_true", help="enumerate one shared formula on twelve tests")
    args = parser.parse_args()
    if args.signatures:
        for signature, size in auxiliary_signatures():
            print(signature, size)
        return
    for prefix in prefixes():
        print(len(prefix), *(value for gate in prefix for value in gate))


if __name__ == "__main__":
    main()
