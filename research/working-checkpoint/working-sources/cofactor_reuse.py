"""Find row relabelings between restriction certificates with equal costs."""

from functools import lru_cache
from itertools import permutations


def canonical(mask, word):
    word &= mask
    return min(word, mask ^ word)


@lru_cache(maxsize=None)
def assignment_permutations(n):
    return [tuple(sum(((x >> i) & 1) << j for i, j in enumerate(perm))
                  for x in range(1 << n)) for perm in permutations(range(n))]


def normalized(mask, word, stock):
    """Return an NPN class and the corresponding old row for every new row."""
    n = len(stock)
    width = 1 << n
    rows = {}
    for i in range(64):
        if not ((mask >> i) & 1):
            continue
        x = sum(((w >> i) & 1) << j for j, w in enumerate(stock))
        if x in rows:
            return None
        rows[x] = i
    if len(rows) != width or n > 5:
        return None
    table = tuple((word >> rows[x]) & 1 for x in range(width))
    full = (1 << width) - 1
    best, best_map = full + 1, None
    for perm in assignment_permutations(n):
        for neg in range(width):
            change = tuple(x ^ neg for x in perm)
            value = sum(table[x] << i for i, x in enumerate(change))
            value = canonical(full, value)
            if value < best:
                best = value
                best_map = tuple(rows[x] for x in change)
    return (n, best), best_map


def pull_map(target_mask, target_rows, source_rows, source_mask):
    """Return the source row read by each row on the representative mask."""
    assert len(target_rows) == len(source_rows)
    fallback = next(i for i in range(64) if not ((source_mask >> i) & 1))
    rows = [fallback] * 64
    for r, j in zip(target_rows, source_rows):
        rows[r] = j
    assert row_pull(rows, source_mask) == target_mask
    return rows


def row_pull(rows, word):
    return sum(((word >> j) & 1) << i for i, j in enumerate(rows))


def select(root, candidates, stock):
    """Return only the reachable checks, with relabelings for equivalent entries."""
    by_key = {(d["mask"], d["fuel"] + 1): d for d in candidates}
    representatives = {}
    labels = {}
    for key, data in by_key.items():
        m, cost = key
        normal = normalized(m, data["table"], stock(m))
        if normal is None:
            continue
        sig, rows = normal
        group = sig, cost
        n = len(data["nodes"])
        old = representatives.get(group)
        if not data.get("transfer_only") and (old is None or (n, m) < (len(by_key[old]["nodes"]), old[0])):
            representatives[group] = key
        labels[key] = group, rows

    steps = {}

    def need(key):
        if key in steps:
            return
        data = by_key[key]
        group, rows = labels.get(key, (None, None))
        representative = representatives.get(group, key)
        if representative != key:
            need(representative)
            rep_mask = representative[0]
            mapping = pull_map(rep_mask, labels[representative][1], rows, key[0])
            assert canonical(rep_mask, row_pull(mapping, data["table"] & key[0])) == canonical(rep_mask, data["table"])
            assert all(canonical(rep_mask, row_pull(mapping, w)) in [0] + stock(rep_mask) for w in stock(key[0]))
            steps[key] = (data, representative, mapping)
        else:
            assert not data.get("transfer_only"), key
            for b in data["bounds"]:
                need((b["mask"], b["cost"]))
            steps[key] = (data, None, None)

    for b in root["bounds"]:
        need((b["mask"], b["cost"]))
    return steps
