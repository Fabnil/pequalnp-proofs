"""Bounded multi-output rewrite search for L-meta-18541."""

import json
from pathlib import Path
import random
import time


INPUTS = 26
OFFSETS = (0, 1, 3, 9)
BOUNDARY = set(OFFSETS)
POINTS = [p for p in range(13) if p not in BOUNDARY]
LINES = {p: sorted((p - d) % 13 for d in OFFSETS if (p - d) % 13) for p in range(13)}
EDGES = [(p, 13 + line) for p in POINTS for line in LINES[p]]


def row(words):
    return sum(1 << w for w in words)


def test_tables():
    all_rows = (1 << INPUTS) - 1
    positive = [[row(e) for e in EDGES]]
    negative = [[]]
    for mask in range(1 << len(POINTS)):
        selected = {p for i, p in enumerate(POINTS) if (mask >> i) & 1}
        forbidden_lines = {l for p, l in EDGES if p in selected}
        negative[0].append(row(selected | BOUNDARY | (set(range(13, 26)) - forbidden_lines)))
    for p in OFFSETS:
        lines = [13 + l for l in LINES[p]]
        positive.append([1 << l for l in lines])
        negative.append([all_rows ^ row(lines)])
    rows = sorted(set(sum(positive + negative, [])))
    idx = {r: i for i, r in enumerate(rows)}
    pos = [row(idx[r] for r in ts) for ts in positive]
    neg = [row(idx[r] for r in ts) for ts in negative]
    inputs = [row(i for i, r in enumerate(rows) if (r >> w) & 1) for w in range(INPUTS)]
    return inputs, pos, neg, (1 << len(rows)) - 1


BASE, POS, NEG, FULL = test_tables()


def seed(rng, line_fraction):
    gates = []

    def gate(op, a, b):
        gates.append((op, a, b))
        return INPUTS + len(gates) - 1

    def union(wires):
        wires = list(wires)
        rng.shuffle(wires)
        while len(wires) > 1:
            i, j = rng.sample(range(len(wires)), 2)
            a, b = wires[max(i, j)], wires[min(i, j)]
            del wires[max(i, j)]
            del wires[min(i, j)]
            wires.append(gate(1, a, b))
        return wires[0]

    selected_lines = {i for i in range(14, 26) if rng.random() < line_fraction}
    stars = {}
    for p, l in EDGES:
        center, leaf = (l, p) if l in selected_lines else (p, l)
        stars.setdefault(center, []).append(leaf)
    indicators = [union(13 + l for l in LINES[p]) for p in OFFSETS]
    incident = union(gate(0, center, union(leaves)) for center, leaves in stars.items())
    return gates, [incident, *indicators]


def evaluate(gates, force=-1, value=0):
    tables = BASE.copy()
    for op, a, b in gates:
        if len(tables) == force:
            tables.append(value)
        else:
            tables.append(tables[a] | tables[b] if op else tables[a] & tables[b])
    return tables


def is_witness(gates, outputs):
    tables = evaluate(gates)
    return all((tables[w] & p) == p and not (tables[w] & n)
               for w, p, n in zip(outputs, POS, NEG))


def compact(gates, outputs, wire, replacement):
    assigned = {w: w for w in range(INPUTS)}
    shared = {}
    result = []

    def visit(w):
        if w in assigned:
            return assigned[w]
        change = replacement if w == wire else gates[w - INPUTS]
        if isinstance(change, int):
            dest = visit(change)
        else:
            op, a, b = change
            a, b = sorted((visit(a), visit(b)))
            if a == b:
                dest = a
            else:
                key = (op, a, b)
                if key not in shared:
                    shared[key] = INPUTS + len(result)
                    result.append(key)
                dest = shared[key]
        assigned[w] = dest
        return dest

    return result, [visit(w) for w in outputs]


def improve(gates, outputs, rng, deadline):
    tables = evaluate(gates)
    dependencies = [0] * INPUTS
    for _, a, b in gates:
        dependencies.append((1 << a) | (1 << b) | dependencies[a] | dependencies[b])
    for wire in range(INPUTS + len(gates) - 1, INPUTS - 1, -1):
        if time.monotonic() >= deadline:
            break
        off, on = evaluate(gates, wire, 0), evaluate(gates, wire, FULL)
        need_one = need_zero = 0
        for w, p, n in zip(outputs, POS, NEG):
            need_one |= p & ~off[w]
            need_zero |= n & on[w]
        sources = [(i, t) for i, t in enumerate(tables)
                   if i != wire and not dependencies[i] & (1 << wire)]
        rng.shuffle(sources)

        def good(t):
            return t & need_one == need_one and not t & need_zero

        for i, t in sources:
            if good(t):
                candidate = compact(gates, outputs, wire, i)
                if len(candidate[0]) < len(gates):
                    return candidate
        pruned, _ = compact(gates, outputs, wire, 0)
        if len(pruned) + 1 >= len(gates):
            continue
        for op in (0, 1):
            allowed = [(i, t) for i, t in sources if (t & need_one == need_one if not op else not t & need_zero)]
            for at, (a, x) in enumerate(allowed):
                for b, y in allowed[at + 1:]:
                    if good(x | y if op else x & y):
                        candidate = compact(gates, outputs, wire, (op, a, b))
                        if len(candidate[0]) < len(gates):
                            return candidate
    return gates, outputs


def main():
    rng = random.Random(18541)
    deadline = time.monotonic() + 27.0
    best = seed(rng, 0.0)
    assert len(best[0]) == 52 and is_witness(*best)
    runs = 0
    while time.monotonic() < deadline and len(best[0]) > 50:
        runs += 1
        gates, outputs = seed(rng, rng.choice((0.0, 0.0, 0.08, 0.18, 0.35, 0.6, 1.0)))
        while time.monotonic() < deadline:
            next_gates, next_outputs = improve(gates, outputs, rng, deadline)
            if len(next_gates) >= len(gates):
                break
            gates, outputs = next_gates, next_outputs
            assert is_witness(gates, outputs)
            if len(gates) < len(best[0]):
                best = gates, outputs
                print(f"Improved to {len(gates)} gates", flush=True)
                if len(gates) <= 50:
                    break
    Path(__file__).with_name("18541-best.json").write_text(json.dumps({
        "gates": best[0], "outputs": best[1], "attempts": runs,
    }) + "\n")
    print(f"{runs} starts. Best exact monotone test witness: {len(best[0])} gates.")


if __name__ == "__main__":
    main()
