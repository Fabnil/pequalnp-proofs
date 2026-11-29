from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random
import sys

from graft_graph_witness import evaluate, graph_mask, input_masks


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def bicliques(edges):
    adj = [sum(1 << (b if a == i else a) for a, b in edges if i in (a, b)) for i in range(8)]
    for a in range(1, 256):
        common = 255
        for i in bits(a):
            common &= adj[i]
        for b in subsets(common):
            if a < b:
                covered = sum(1 << i for i, (u, v) in enumerate(edges)
                              if ((a >> u & 1) and (b >> v & 1)) or ((a >> v & 1) and (b >> u & 1)))
                yield a, b, covered, bin(a | b).count('1')


def witness(choices, rng):
    terms = [set(bits(side)) for pair in choices for side in pair[:2]]
    gates = []
    values = [1 << i for i in range(8)]
    intern = {value: i for i, value in enumerate(values)}

    def merge(a, b):
        value = values[a] | values[b]
        if value not in intern:
            intern[value] = len(values)
            values.append(value)
            gates.append(('or', a, b))
        return intern[value]

    while any(len(t) >= 2 for t in terms):
        freq = Counter((a, b) for term in terms for a, b in combinations(sorted(term), 2))
        best = max(freq.values())
        a, b = rng.choice(sorted(pair for pair, score in freq.items() if score == best))
        new = merge(a, b)
        for term in terms:
            if a in term and b in term:
                term.difference_update((a, b))
                term.add(new)

    reduced = [next(iter(term)) for term in terms]
    products = []
    for a, b in zip(reduced[::2], reduced[1::2]):
        gates.append(('and', a, b))
        products.append(7 + len(gates))
    out = products[0]
    for b in products[1:]:
        gates.append(('or', out, b))
        out = 7 + len(gates)
    return gates


def exact_cover(edges, limit, rng, max_tries):
    all_edges = (1 << len(edges)) - 1
    candidates = list(bicliques(edges))
    by_edge = [[item for item in candidates if item[2] >> i & 1] for i in range(len(edges))]
    order = sorted(range(len(edges)), key=lambda i: len(by_edge[i]))

    @lru_cache(None)
    def feasible(rem, budget):
        if not rem:
            return True
        if budget < 2:
            return False
        i = next(i for i in order if rem >> i & 1)
        choices = by_edge[i]
        # A larger set with the same cost dominates a smaller one for this bound.
        return any(feasible(rem & ~m, budget - price) for _, _, m, price in choices if price <= budget)

    def extract(rem, budget):
        if not rem:
            return []
        i = next(i for i in order if rem >> i & 1)
        branches = by_edge[i].copy()
        rng.shuffle(branches)
        for item in branches:
            _, _, m, price = item
            if price <= budget and feasible(rem & ~m, budget - price):
                return [item, *extract(rem & ~m, budget - price)]
        raise AssertionError('Missing feasible choice')

    # Direct covers at the desired size, then wider formula covers with shared ORs.
    tried = set()
    best_size = 100
    best_gates = None
    for budget in range(limit + 1, limit + 5):
        if not feasible(all_edges, budget):
            continue
        for _ in range(max_tries):
            choices = extract(all_edges, budget)
            key = tuple(sorted(choices))
            if key in tried and rng.randrange(7):
                continue
            tried.add(key)
            gates = witness(choices, rng)
            if len(gates) < best_size:
                best_gates, best_size = gates, len(gates)
            if len(gates) <= limit:
                return gates, best_size
    return best_gates, best_size


def main():
    source = json.loads(Path(sys.argv[1]).read_text())
    output = Path(sys.argv[2])
    source.sort(key=lambda r: (r['lower'], len(r['constrained'])), reverse=True)
    rng = random.Random(20261127)
    table = input_masks(8)
    found = []
    for row in source:
        if len(sys.argv) > 3 and row['id'] not in sys.argv[3:]:
            continue
        gates, size = exact_cover(row['edges'], row['lower'], rng, 220)
        print(row['id'], row['lower'], size if size != 100 else 'none', flush=True)
        if gates is not None and size <= row['lower']:
            assert evaluate(gates, table)[-1] == graph_mask(row['edges'], table)
            found.append(dict(row, witness=gates, witness_size=len(gates)))
            output.write_text(json.dumps(found, indent=2) + '\n')
            print('Matched lower and upper bounds', row['id'], len(gates), flush=True)


if __name__ == '__main__':
    main()
