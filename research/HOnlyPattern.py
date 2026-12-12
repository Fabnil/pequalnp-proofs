"""Finite lemmas for HOnlyPattern.md. Run with Python 3.9+ and no dependencies."""

from itertools import combinations, combinations_with_replacement, product

# Each point's incident-line mask, in the order used in the AG25 statement.
MASKS = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)
ALL_LINES = (1 << 30) - 1
POINTS = range(25)


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def pencil(p):
    x, y = divmod(p, 5)
    finite = sum(1 << (5 * s + (y - s * x) % 5) for s in range(5))
    return finite | (1 << (25 + x))


def hits(points):
    result = 0
    for p in points:
        result |= MASKS[p]
    return result


def point_mask(points):
    return sum(1 << p for p in points)


def catalogue(r, c):
    """All r-point sets with exactly c exterior lines, paired with those lines."""
    result = []
    for pts in combinations(POINTS, r):
        exterior = ALL_LINES ^ hits(pts)
        if bin(exterior).count("1") == c:
            result.append((point_mask(pts), exterior))
    return result


def check_low_degree(fives, sixes):
    """Check the two forbidden local configurations, translating the point to 0."""
    f0 = [(rows, cols) for rows, cols in fives if rows & 1]
    a0 = [(rows, cols) for rows, cols in sixes if rows & 1]
    for (x, u), (y, v) in combinations_with_replacement(f0, 2):
        require(u & v, ("disjoint five-five", x, y))

    disjoint = 0
    for (x, u), (y, v) in product(f0, a0):
        if u & v:
            continue
        disjoint += 1
        missing = ALL_LINES & ~(MASKS[0] | u | v)
        available = sum((m & missing) == 0 for m in MASKS)
        require(available < 10, ("five-six", x, y, available))
    print("At point 0:", len(f0), "fives,", len(a0), "sixes,",
          disjoint, "disjoint five-six column pairs")


def options(p, H, hit_H, through_p):
    """Two arc slots for a marked p. A repeated arc is allowed."""
    candidates = [(rows, cols) for rows, cols in through_p if rows & H == 1 << p]
    required = hit_H & ~MASKS[p]
    return [(X, Y) for X, Y in combinations_with_replacement(candidates, 2)
            if required & ~(X[1] | Y[1]) == 0]


def obstructed(pairs, H, hit_H):
    # Mark points appearing in at least j chosen slots, for j = 1, 2, 3, 4.
    one = two = three = four = 0
    chosen = [slot for pair in pairs for slot in pair]
    for rows, _ in chosen:
        four |= three & rows
        three |= two & rows
        two |= one & rows
        one |= rows
    if four & ~H:
        return True
    remaining = three & ~H
    while remaining:
        bit = remaining & -remaining
        q = bit.bit_length() - 1
        missing = hit_H & ~MASKS[q]
        for rows, cols in chosen:
            if rows & bit:
                missing &= ~cols
        if missing:
            return True
        remaining ^= bit
    return False


def check_patterns(h, by_point):
    # Any noncollinear triple maps to 0, 1, 5 in this indexing.
    basis = (0, 1, 5)
    rest = [p for p in POINTS if p not in basis]
    checked = active = cases = 0
    for tail in combinations(rest, h - 3):
        checked += 1
        pts = basis + tail
        H, hit_H = point_mask(pts), hits(pts)
        choices = {p: options(p, H, hit_H, by_point[p]) for p in pts}
        possible = [p for p in pts if choices[p]]
        if len(possible) < 9 - h:
            continue
        active += 1
        for marks in combinations(possible, 9 - h):
            for pairs in product(*(choices[p] for p in marks)):
                cases += 1
                require(obstructed(pairs, H, hit_H), ("unobstructed", pts, marks, pairs))
    print("h =", h, "normalized sets", checked, "with choices", active,
          "obstructed tuples", cases)


def main():
    require(tuple(map(pencil, POINTS)) == MASKS, "incidence mismatch")
    fives, sixes = catalogue(5, 10), catalogue(6, 9)
    print("Catalogue:", len(fives), "fives,", len(sixes), "sixes")
    check_low_degree(fives, sixes)
    by_point = [[slot for slot in sixes if slot[0] & (1 << p)] for p in POINTS]
    for h in [5, 6]:
        check_patterns(h, by_point)


if __name__ == "__main__":
    main()
