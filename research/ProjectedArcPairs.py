"""Three marked points suffice. Run beside HOnlyPattern.py with Python 3.9+."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product

from HOnlyPattern import (
    ALL_LINES, MASKS, POINTS, catalogue, check_low_degree, hits, pencil,
    point_mask, require,
)


def options(pts, p, sixes):
    """Group possible arc pairs at p by every compatible nine-line mask."""
    marked = point_mask(pts)
    exterior = ALL_LINES ^ hits(pts)
    candidates = [a for a in sixes if a[0] & marked == 1 << p]
    choices = defaultdict(list)
    for x, y in combinations_with_replacement(candidates, 2):
        missed = ALL_LINES & ~(MASKS[p] | x[1] | y[1])
        need = 9 - bin(missed).count("1")
        if missed & ~exterior or need < 0:
            continue
        free = [i for i in range(30) if (exterior & ~missed) & (1 << i)]
        for extra in combinations(free, need):
            choices[missed | point_mask(extra)].append((x, y))
    return choices


def forced_points(pts, mask, pairs):
    chosen = [slot for pair in pairs for slot in pair]
    count = 0
    for q in POINTS:
        if q in pts:
            continue
        here = [cols for rows, cols in chosen if rows & (1 << q)]
        if len(here) >= 4:
            count += 1
        elif len(here) == 3:
            missed = ALL_LINES & ~(MASKS[q] | mask | here[0] | here[1] | here[2])
            if missed:
                count += 1
    return count


def main():
    require(tuple(map(pencil, POINTS)) == MASKS, "incidence mismatch")
    sixes = catalogue(6, 9)
    check_low_degree(catalogue(5, 10), sixes)
    for pts in [(0, 1, 2), (0, 1, 5)]:
        a, b, c = [options(pts, p, sixes) for p in pts]
        masks = a.keys() & b.keys() & c.keys()
        cases = 0
        least = None
        for mask in masks:
            for pairs in product(a[mask], b[mask], c[mask]):
                n = forced_points(pts, mask, pairs)
                require(n >= 3, ("too few forced points", pts, mask, pairs, n))
                least = n if least is None else min(least, n)
                cases += 1
        print(pts, "masks", len(masks), "tuples", cases, "minimum", least)


if __name__ == "__main__":
    main()
