from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import re
import sys
import time

TARGET = 14500150567228511850
ROW = [0xFF << (8 * i) for i in range(8)]
COL = [0x0101010101010101 << i for i in range(8)]
SOURCE = ROW + COL
rng = random.Random(25014)

def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x

def weight(mask):
    return bin(mask).count("1")

def circuit_value(gates, output):
    w = SOURCE.copy()
    for op, a, b in gates:
        w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[output]

def clause_mask(support):
    mask = 0
    for i in bits(support):
        mask |= SOURCE[i]
    return mask

def pair(support_a, support_b):
    a, b = sorted((support_a, support_b))
    return clause_mask(a) & clause_mask(b), a, b

def generate_factors():
    rects = [(0, 0, 0)]
    rowbits = [(TARGET >> (8 * r)) & 255 for r in range(8)]
    for rs in range(1, 256):
        cs = 255
        for r in bits(rs):
            cs &= rowbits[r]
        block = cs
        while block:
            mask = sum(block << (8 * r) for r in bits(rs))
            rects.append((mask, rs, block))
            block = (block - 1) & cs
    results = []
    for (mask_a, rows_a, cols_a), (mask_b, rows_b, cols_b) in combinations(rects, 2):
        if rows_a & rows_b or cols_a & cols_b:
            continue
        s, t = sorted((rows_a | (cols_b << 8), rows_b | (cols_a << 8)))
        assert s and t
        results.append((mask_a | mask_b, s, t))
    return results

def synthesize(factors, pick):
    gates = []
    support = [1 << i for i in range(16)]
    known = {v: i for i, v in enumerate(support)}
    goal = [set(bits(s)) for _, s, t in factors for s in (s, t)]

    def union(a, b):
        new = support[a] | support[b]
        if new in known:
            return known[new]
        index = 16 + len(gates)
        gates.append(("or", a, b))
        support.append(new)
        known[new] = index
        return index

    while True:
        counts = Counter(c for g in goal for c in combinations(sorted(g), 2))
        common = [(a, b) for (a, b), n in counts.items() if n >= 2]
        if not common:
            break
        largest = max(counts[c] for c in common)
        if pick:
            a, b = rng.choice([p for p in common if counts[p] == largest])
        else:
            a, b = min(p for p in common if counts[p] == largest)
        wire = union(a, b)
        for g in goal:
            if a in g and b in g:
                g.remove(a)
                g.remove(b)
                g.add(wire)
    taps = []
    for g in goal:
        data = sorted(g)
        while len(data) > 1:
            a, b = data[:2]
            data = data[2:] + [union(a, b)]
        taps.append(data[0])
    gates_top = []
    for a, b in zip(taps[::2], taps[1::2]):
        gates_top.append(16 + len(gates))
        gates.append(("and", a, b))
    previous = gates_top[0]
    for last in gates_top[1:]:
        gates.append(("or", previous, last))
        previous = 15 + len(gates)
    return gates, previous

def load_current(path):
    text = Path(path).read_text()
    code = [(op, int(a), int(b)) for op, a, b in re.findall(
        r"GateOp\.(and|or), inputs := \[(\d+), (\d+)\]", text
    )]
    result = int(re.search(r"output := (\d+)", text)[1])
    assert len(code) == 29 and circuit_value(code, result) == TARGET
    supports = [1 << i for i in range(16)]
    factors = []
    for op, a, b in code:
        if op == "or":
            supports.append(supports[a] | supports[b])
        else:
            assert supports[a] and supports[b]
            factors.append(pair(supports[a], supports[b]))
            supports.append(0)
    return code, result, factors

def coverage(factors):
    z = 0
    for v, _, _ in factors:
        z |= v
    return z

def mutate(factors, pool):
    order = list(range(len(factors)))
    rng.shuffle(order)
    for i in order:
        front = factors[:i] + factors[i+1:]
        need = TARGET & ~coverage(front)
        if not need and front:
            yield front
        options = [p for p in pool if p[0] & need == need]
        if not options:
            continue
        goals = [x for _, a, b in front for x in (a, b)]
        def merit(p):
            _, a, b = p
            base = weight(a) + weight(b)
            shared = sum(max((weight(z & g) for g in goals), default=1) for z in (a,b))
            return base - 0.75 * shared, base
        for chosen in sorted(options, key=merit)[:24]:
            yield front + [chosen]

def main(source, out):
    code, output, orig = load_current(source)
    factors = generate_factors()
    best = (code, output, orig)
    current = orig
    assert len(current) == 5 and coverage(current) == TARGET
    print("candidate factors", len(factors), "starting coverage", [weight(v) for v, _, _ in current], flush=True)
    deadline = time.monotonic() + 11
    tries = 0
    while time.monotonic() < deadline:
        change = None
        for option in mutate(current, factors):
            new_code, new_output = synthesize(option, True)
            tries += 1
            if len(new_code) < len(best[0]):
                assert circuit_value(new_code, new_output) == TARGET
                best = (new_code, new_output, option)
                print("best", len(new_code), "after", tries, flush=True)
                if len(new_code) <= 26:
                    Path(out).write_text(json.dumps(best[:2]))
                    return
            score = len(new_code) + rng.random()
            if change is None or score < change[0]:
                change = score, option
            if time.monotonic() >= deadline:
                break
        if change is None:
            break
        cost, current = change
        if rng.random() < .16:
            current = best[2]
    print("finished", tries, "best", len(best[0]), flush=True)
    Path(out).write_text(json.dumps(best[:2]))

if __name__ == "__main__":
    main(*sys.argv[1:])
