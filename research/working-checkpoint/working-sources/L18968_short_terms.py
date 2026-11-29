from itertools import combinations_with_replacement

from L18968_masks import available, extra_coverage, target


def terms(a, b):
    return a & b, a | b


base = tuple(available.values())
seen_one = {
    out: (a, b, mode)
    for a, b in combinations_with_replacement(base, 2)
    for mode, out in enumerate(terms(a, b))
    if out not in base
}
known = set(base) | seen_one.keys()
seen_two = {
    out: (a, b, mode)
    for a in seen_one
    for b in base
    for mode, out in enumerate(terms(a, b))
    if out not in known
}
for cost, table in ((1, seen_one), (2, seen_two)):
    dense = [(extra_coverage(x), x) for x in table if x & ~target == 0 and extra_coverage(x) > cost]
    print(cost, len(table), "over-budget safe terms", sorted(dense, reverse=True)[:8])
print("three gate shapes")
for kind, iterable in (
    ("1+1", combinations_with_replacement(seen_one, 2)),
    ("2+0", ((a, b) for a in seen_two for b in base)),
):
    best = 0
    useful = set()
    for a, b in iterable:
        for x in terms(a, b):
            if x & ~target != 0:
                continue
            score = extra_coverage(x)
            best = max(best, score)
            if score > 3:
                useful.add(x)
    print(kind, "max", best, "over-budget safe terms", sorted(useful)[:8])
