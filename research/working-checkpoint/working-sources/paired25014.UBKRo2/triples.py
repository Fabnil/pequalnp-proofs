from itertools import combinations
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sym_cover25014 import graph, indices, plans, union_basis
from synth import PAIRING, TABLE


def terms():
    target, _, bicliques = graph()
    edges = [(i, j) for i, j in combinations(range(8), 2)
             if TABLE >> (8 * i + PAIRING[j]) & 1]
    others = [(i, j) for i, j in combinations(range(8), 2) if (i, j) not in edges]
    rows = edges + others
    masks = [sum(1 << k for k, (a, b) in enumerate(rows) if s >> a & 1 or s >> b & 1) for s in range(256)]
    negative = ((1 << len(rows)) - 1) ^ target
    plus = []
    for a in range(1, 256):
        va = masks[a]
        for b in range(a + 1, 256):
            if a & b in (a, b):
                continue
            both = va & masks[b]
            for c in range(b + 1, 256):
                if a & b & c or a & c in (a, c) or b & c in (b, c):
                    continue
                value = both & masks[c]
                if not value or value & negative or value in (both, va & masks[c], masks[b] & masks[c]):
                    continue
                supports = frozenset(x for x in (a, b, c) if x & (x - 1))
                plus.append((value, supports, (a, b, c)))
    simple = [(value, supports, (a, b)) for value, supports, a, b in bicliques]
    plus.sort(key=lambda t: (-bin(t[0]).count('1'), sum(bin(s).count('1') - 1 for s in t[1]), t[2]))
    return target, simple, plus


def try_cover(target, simple, extended, limit, deadline):
    if limit < 3:
        return
    by_edge = {i: [t for t in simple if t[0] >> i & 1] for i in indices(target)}
    tested = 0
    cache = set()

    def go(needed, supports, count):
        nonlocal tested
        tested += 1
        if tested % 256 == 0 and time.monotonic() > deadline:
            raise TimeoutError
        state = needed, supports, count
        if state in cache:
            return None
        cache.add(state)
        room = limit + 1 - count
        if len(supports) > room:
            return None
        if not needed:
            basis = union_basis(supports, room)
            return ([], basis) if basis is not None else None
        if room < len(supports) + 2:
            return None
        edge = min(indices(needed), key=lambda i: len(by_edge[i]))
        for term in by_edge[edge]:
            hit, more, cs = term
            extra = supports | more
            if len(extra) > room - 2:
                continue
            new = go(needed & ~hit, extra, count + len(cs))
            if new is not None:
                return [term, *new[0]], new[1]
        return None

    try:
        for term in extended:
            hit, supports, cs = term
            new = go(target & ~hit, supports, len(cs))
            if new is not None:
                return 'found', tested, [term, *new[0]], new[1]
    except TimeoutError:
        return 'timeout', tested, None, None
    return 'exhausted', tested, None, None


def assemble(chosen, basis):
    gates = []

    def add(op, a, b):
        wire = 16 + len(gates)
        gates.append((op, a, b))
        return wire

    known = {1 << i: add('or', i, 8 + col) for i, col in enumerate(PAIRING)}
    for w in sorted(basis):
        a, b = next(ab for required, ab in plans(w).items() if required <= basis)
        known[w] = add('or', known[a], known[b])
    outputs = []
    for _, _, cs in chosen:
        wire = known[cs[0]]
        for c in cs[1:]:
            wire = add('and', wire, known[c])
        outputs.append(wire)
    loop_left = add('or', 7, 8 + PAIRING[6])
    loop_right = add('or', 6, 8 + PAIRING[7])
    outputs.append(add('and', loop_left, loop_right))
    wire = outputs[0]
    for x in outputs[1:]:
        wire = add('or', wire, x)

    bank = [0xff << (8 * i) for i in range(8)] + [sum(1 << (8 * i + j) for i in range(8)) for j in range(8)]
    for op, a, b in gates:
        bank.append(bank[a] | bank[b] if op == 'or' else bank[a] & bank[b])
    assert bank[wire] == TABLE
    return gates


if __name__ == '__main__':
    target, simple, extended = terms()
    print('biclique terms', len(simple), 'essential three-clause terms', len(extended), flush=True)
    status, checks, chosen, basis = try_cover(target, simple, extended, 14, time.monotonic() + 12)
    print(status, checks, flush=True)
    if chosen is not None:
        gates = assemble(chosen, basis)
        assert len(gates) <= 26
        print('verified', len(gates), gates, flush=True)
        Path(__file__).with_name('witness-full.txt').write_text(''.join(f'{o} {a} {b}\n' for o, a, b in gates))
