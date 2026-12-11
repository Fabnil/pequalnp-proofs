from collections import Counter, defaultdict
from itertools import combinations, product


POINTS = range(25)
ALL_LINES = (1 << 30) - 1
PENCILS = [
    sum(1 << (5 * slope + (y - slope * x) % 5) for slope in range(5))
    | (1 << (25 + x))
    for x, y in product(range(5), repeat=2)
]


def popcount(mask):
    return bin(mask).count("1")


def hit(rows):
    mask = 0
    for point in rows:
        mask |= PENCILS[point]
    return mask


arcs = {
    rows: mask
    for rows in combinations(POINTS, 6)
    for mask in [hit(rows)]
    if popcount(mask) == 21
}
anchor = (0, 1, 5, 6, 13, 23)
assert len(arcs) == 1000


def affine_image(matrix, offset):
    a, b, c, d = matrix
    u, v = offset
    return tuple(
        sorted(
            5 * ((a * x + b * y + u) % 5) + (c * x + d * y + v) % 5
            for x, y in (divmod(p, 5) for p in anchor)
        )
    )


orbit = {
    affine_image((a, b, c, d), offset)
    for a, b, c, d in product(range(5), repeat=4)
    if (a * d - b * c) % 5
    for offset in product(range(5), repeat=2)
}
assert orbit == arcs.keys()

companions = {
    p: [
        (left, right)
        for left, right in combinations(
            (rows for rows in arcs if p in rows and rows != anchor), 2
        )
        if arcs[anchor] & arcs[left] & arcs[right] == PENCILS[p]
    ]
    for p in anchor
}
assert all(len(pairs) == 2 for pairs in companions.values())


def marked_patterns(count):
    for marked in combinations(anchor, count):
        for chosen in product(*(companions[p] for p in marked)):
            yield marked, {anchor, *(rows for pair in chosen for rows in pair)}


def forced_patterns(count):
    for _, pattern in marked_patterns(count):
        yield pattern


def forced_rows(pattern):
    return [[arcs[rows] for rows in pattern if p in rows] for p in POINTS]


def excess(point_masks):
    return sum(max(0, len(masks) - 3) for masks in point_masks)


def residual_columns(p, masks):
    residual = ALL_LINES ^ PENCILS[p]
    for mask in masks:
        residual &= mask
    return residual


def admissible_rows(columns):
    return tuple(p for p, pencil in enumerate(PENCILS) if pencil & columns == 0)


def allowable_rescues(point_masks, spare):
    deficient = [
        (p, residual_columns(p, masks))
        for p, masks in enumerate(point_masks)
        if len(masks) == 3 and residual_columns(p, masks)
    ]
    for rescued in combinations(deficient, max(0, len(deficient) - spare)):
        columns = 0
        forbidden = 0
        for p, uncovered in rescued:
            columns |= uncovered
            forbidden |= PENCILS[p]
        if columns & forbidden == 0:
            yield columns


def minimum_rescue_columns(pattern):
    point_masks = forced_rows(pattern)
    spare = 3 - excess(point_masks)
    if spare < 0:
        return "excess"
    return min(map(popcount, allowable_rescues(point_masks, spare)), default=31)


five = Counter(excess(forced_rows(pattern)) for pattern in forced_patterns(5))
four = Counter(minimum_rescue_columns(pattern) for pattern in forced_patterns(4))
three = Counter(minimum_rescue_columns(pattern) for pattern in forced_patterns(3))
assert five == {9: 48, 10: 60, 11: 60, 12: 24}
assert four == {"excess": 132, 31: 108}
assert three == {31: 96, 5: 24, 6: 40}
print("Five marked points, forced arc excess:", dict(sorted(five.items())))
print("Four marked points, rescue columns:", dict(four))
print("Three marked points, rescue columns:", dict(three))


admissible_rescue_sizes = Counter(
    len(admissible_rows(columns))
    for pattern in forced_patterns(3)
    for masks in [forced_rows(pattern)]
    for columns in allowable_rescues(masks, 3 - excess(masks))
    if popcount(columns) <= 5
)
assert admissible_rescue_sizes == {8: 24}

maximum_partner_rows = max(
    len(admissible_rows(residual_columns(p, [arcs[anchor], hit_mask])))
    for p in anchor
    for rows, hit_mask in arcs.items()
    if p in rows
)
assert maximum_partner_rows == 6


def arc_degree_bound(forced, uncovered, baseline):
    if not uncovered or forced <= 1:
        return max(forced, baseline)
    extra = 2 if len(admissible_rows(uncovered)) < 6 else 1
    return forced + extra


def demand_at_rows(pattern):
    return [
        (len(masks), residual_columns(p, masks))
        for p, masks in enumerate(forced_rows(pattern))
    ]


minimum_arc_demands = [
    min(
        sum(arc_degree_bound(k, u, 3) for k, u in demand_at_rows(pattern))
        for pattern in forced_patterns(count)
    )
    for count in (3, 4)
]
assert minimum_arc_demands == [85, 90]

five_row_demands = []
for marked, pattern in marked_patterns(3):
    demand = demand_at_rows(pattern)
    candidates = {
        rows for k, u in demand if k >= 2 and u
        for rows in [admissible_rows(u)] if len(rows) == 5
    }
    for rows in candidates:
        if set(rows) & set(marked):
            continue
        hit_mask = hit(rows)
        five_row_demands.append(sum(
            arc_degree_bound(k, u & hit_mask, 2) if p in rows else arc_degree_bound(k, u, 3)
            for p, (k, u) in enumerate(demand)
        ))
assert min(five_row_demands) == 79
print("Three and four marked points, minimum arc demands:", minimum_arc_demands)
print("Three marked points and five-row exception, minimum arc demand:", min(five_row_demands))


def weak_companions(p):
    pairs = defaultdict(list)
    for left, right in combinations((rows for rows in arcs if p in rows and rows != anchor), 2):
        uncovered = residual_columns(p, [arcs[anchor], arcs[left], arcs[right]])
        if popcount(uncovered) <= 2:
            pairs[uncovered].append((left, right))
    return pairs


weak_pairs = {p: weak_companions(p) for p in anchor}


def fits_two_columns(cols):
    submasks = [0, *(1 << col for col in cols)]
    if len(cols) == 2:
        submasks.append(submasks[1] | submasks[2])
    free = submasks[-1]
    pairs = {p: [pair for u in submasks for pair in weak_pairs[p][u]] for p in anchor}
    ordered = sorted(anchor, key=lambda p: len(pairs[p]))

    def search(left, pattern):
        if not left:
            return True
        p, *pending = left
        already = {rows for rows in pattern if p in rows and rows != anchor}
        for first, second in pairs[p]:
            if not already <= {first, second}:
                continue
            enlarged = pattern | {first, second}
            masks = forced_rows(enlarged)
            if any(len(masks[q]) > 3 for q in anchor):
                continue
            bad = sum(
                len(through) == 3 and residual_columns(q, through) & ~free != 0
                for q, through in enumerate(masks)
            )
            if excess(masks) + bad <= 3 and search(pending, enlarged):
                return True
        return False

    return search(ordered, {anchor})


for count in (1, 2):
    assert not any(fits_two_columns(cols) for cols in combinations(range(30), count))
print("No compatible six-point patterns even with one or two columns removed.")
