"""Search covers with two arbitrary loop terms and three symmetric terms."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import time

from sym_cover25014 import PAIRING, TARGET, graph, indices, union_basis, plans
from synthesize25014 import generate_factors, synthesize, circuit_value, weight


def paired_support(vertices):
    return sum((1 << i) | (1 << (8 + PAIRING[i])) for i in indices(vertices))


def cover_value(supports, basis):
    gates = []
    known = {1 << i: i for i in range(16)}
    for w in sorted(basis):
        a, b = next(ab for need, ab in plans(w).items() if need <= basis)
        known[w] = 16 + len(gates)
        gates.append(("or", known[a], known[b]))
    outputs = []
    for _, a, b in supports:
        outputs.append(16 + len(gates))
        gates.append(("and", known[a], known[b]))
    wire = outputs[0]
    for b in outputs[1:]:
        gates.append(("or", wire, b))
        wire = 15 + len(gates)
    assert circuit_value(gates, wire) == TARGET
    return gates, wire


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=int, default=15)
    args = parser.parse_args()
    end = time.monotonic() + args.seconds
    _, loops, terms = graph()
    loop_left, loop_right = (1 << (8 * i + PAIRING[i]) for i in loops)
    loops_mask = loop_left | loop_right
    cells = [(1 << (8 * i + PAIRING[j]), 1 << (8 * j + PAIRING[i]))
             for i, j in combinations(range(8), 2) if TARGET >> (8 * i + PAIRING[j]) & 1]
    terms = [(sum(cells[i][0] | cells[i][1] for i in indices(m)), paired_support(a), paired_support(b))
             for m, _, a, b in terms]
    loop_terms = {loop_left: [], loop_right: []}
    for f in generate_factors():
        kind = f[0] & loops_mask
        if kind in loop_terms:
            loop_terms[kind].append(f)
    for v in loop_terms.values():
        v.sort(key=lambda t: (weight(t[1]) + weight(t[2]), -weight(t[0])))
    left, right = loop_terms[loop_left], loop_terms[loop_right]
    hits = [0] * 64
    for i, f in enumerate(right):
        for bit in indices(f[0]):
            hits[bit] |= 1 << i
    base = frozenset(paired_support(1 << i) for i in range(8))
    limit = (1 << len(right)) - 1
    triples = []
    for x, y, z in combinations(terms, 3):
        union = x[0] | y[0] | z[0]
        if any(f[0] | union2 == union2 for f, union2 in
               ((x, y[0] | z[0]), (y, x[0] | z[0]), (z, x[0] | y[0]))):
            continue
        needed = frozenset(w for t in (x, y, z) for w in t[1:]) | base
        triples.append((-weight(union), len(needed), union, needed, (x, y, z)))
    triples.sort(key=lambda row: row[:2])
    visits = 0
    best = 28
    for _, _, covered, needed, triple in triples:
        if time.monotonic() > end:
            break
        missing = TARGET & ~(covered | loops_mask)
        for a in left:
            required = missing & ~a[0]
            compatible = limit
            for b in indices(required):
                compatible &= hits[b]
                if not compatible:
                    break
            for i in indices(compatible):
                b = right[i]
                fs = triple + (a, b)
                visits += 1
                gates, out = synthesize(fs, False)
                if len(gates) < best:
                    best = len(gates)
                    print("best size", best, "after", visits, flush=True)
                if len(gates) <= 26:
                    assert circuit_value(gates, out) == TARGET
                    args.out.write_text(json.dumps([gates, out]) + "\n")
                    return
                if len(gates) == 27:
                    wanted = needed | frozenset(w for w in a[1:] + b[1:] if w & (w - 1))
                    basis = union_basis(wanted, 17) if len(wanted) <= 17 else None
                    if basis is not None:
                        args.out.write_text(json.dumps(cover_value(fs, basis)) + "\n")
                        print("exact OR basis after", visits, flush=True)
                        return
                if visits % 64 == 0 and time.monotonic() > end:
                    print("bounded search", visits, "best", best, flush=True)
                    return
    print("bounded search", visits, "best", best, flush=True)


if __name__ == "__main__":
    main()
