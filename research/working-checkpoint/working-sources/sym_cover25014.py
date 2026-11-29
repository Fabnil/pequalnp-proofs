"""Exact OR sharing for symmetric biclique covers of the L-meta-25014 promise matrix."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import time


TARGET = 14500150567228511850
PAIRING = (2, 3, 5, 6, 1, 0, 4, 7)
SIZE = 8


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def graph():
    rows = [sum(((TARGET >> (8 * i + col)) & 1) << j for j, col in enumerate(PAIRING))
            for i in range(SIZE)]
    assert all((rows[i] >> j) & 1 == (rows[j] >> i) & 1 for i, j in combinations(range(SIZE), 2))
    loops = [i for i in range(SIZE) if rows[i] & (1 << i)]
    neighbors = [row & ~(1 << i) for i, row in enumerate(rows)]
    edge = {(i, j): 1 << k for k, (i, j) in enumerate((
        (i, j) for i, j in combinations(range(SIZE), 2) if neighbors[i] & (1 << j)
    ))}
    terms = []
    for a in range(1, 1 << SIZE):
        common = (1 << SIZE) - 1
        for i in indices(a):
            common &= neighbors[i]
        for b in submasks(common):
            if a < b:
                mask = sum(edge[min(i, j), max(i, j)] for i in indices(a) for j in indices(b))
                outputs = frozenset(x for x in (a, b) if x & (x - 1))
                terms.append((mask, outputs, a, b))
    terms.sort(key=lambda t: (-len(list(indices(t[0]))), len(t[1]), t[2:]))
    return sum(edge.values()), loops, terms


@lru_cache(maxsize=None)
def plans(target):
    result = {}
    for a in submasks(target):
        if a == target:
            continue
        need = target ^ a
        for shared in [0, *submasks(a)]:
            b = shared | need
            if a < b < target:
                key = frozenset(x for x in (a, b) if x & (x - 1))
                result.setdefault(key, (a, b))
    return result


@lru_cache(maxsize=None)
def union_basis(wires, cap):
    choices = None
    for w in sorted(wires):
        needed = {p - wires for p in plans(w)}
        if frozenset() in needed:
            continue
        needed = {p for p in needed if len(p) + len(wires) <= cap}
        if not needed:
            return None
        if choices is None or len(needed) < len(choices):
            choices = needed
    if choices is None:
        return wires
    for extra in sorted(choices, key=lambda a: (len(a), tuple(sorted(a)))):
        found = union_basis(wires | extra, cap)
        if found is not None:
            return found
    return None


def search(term_limit, cap, remaining, terms, deadline, initial=frozenset()):
    by_edge = {i: [j for j, t in enumerate(terms) if t[0] & (1 << i)] for i in indices(remaining)}
    visits = 0
    memo = set()

    def go(edges, needed, left):
        nonlocal visits
        visits += 1
        if visits % 128 == 0 and time.monotonic() > deadline:
            raise TimeoutError
        if not edges:
            basis = union_basis(needed, cap)
            return ([], basis) if basis is not None else None
        if not left:
            return None
        state = edges, needed, left
        if state in memo:
            return None
        memo.add(state)
        choices = [j for j in by_edge[min(indices(edges), key=lambda i: len(by_edge[i]))]
                   if len(terms[j][1] | needed) <= cap]
        for j in choices:
            cells, supports, _, _ = terms[j]
            rest = go(edges & ~cells, needed | supports, left - 1)
            if rest is not None:
                return [j] + rest[0], rest[1]
        return None

    try:
        answer = go(remaining, initial, term_limit)
    except TimeoutError:
        return "timeout", visits, None
    return ("found" if answer else "exhausted"), visits, answer


def assemble(terms, basis, loops):
    gates = []

    def add(op, a, b):
        wire = 16 + len(gates)
        gates.append((op, a, b))
        return wire

    known = {1 << i: add("or", i, 8 + col) for i, col in enumerate(PAIRING)}
    for w in sorted(basis):
        a, b = next(ab for need, ab in plans(w).items() if need <= basis)
        known[w] = add("or", known[a], known[b])
    out = [add("and", known[a], known[b]) for _, _, a, b in terms]
    out.extend(add("and", i, 8 + PAIRING[i]) for i in loops)
    wire = out[0]
    for other in out[1:]:
        wire = add("or", wire, other)
    bank = [0xff << (8 * i) for i in range(8)] + [sum(1 << (8 * i + j) for i in range(8)) for j in range(8)]
    for op, a, b in gates:
        bank.append(bank[a] | bank[b] if op == "or" else bank[a] & bank[b])
    assert bank[wire] == TARGET
    return gates, wire


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=int, default=8)
    args = parser.parse_args()
    edges, loops, terms = graph()
    print(f"{len(terms)} terms, {len(list(indices(edges)))} non-loop edges, loops={loops}", flush=True)
    print("sizes", sorted(Counter(len(list(indices(t[0]))) for t in terms).items()), flush=True)
    base = 8 + 2 * len(loops) - 1
    deadline = time.monotonic() + args.seconds
    for k in range(1, (26 - base) // 2 + 1):
        cost = 26 - base - 2 * k
        status, visited, result = search(k, cost, edges, terms, deadline)
        print(f"k={k}, unions≤{cost}: {status}, states={visited}", flush=True)
        if result is not None:
            choices, basis = result
            program = assemble([terms[i] for i in choices], basis, loops)
            args.out.write_text(json.dumps(program) + "\n")
            print("verified size", len(program[0]), flush=True)
            return
        if status == "timeout":
            return


if __name__ == "__main__":
    main()
