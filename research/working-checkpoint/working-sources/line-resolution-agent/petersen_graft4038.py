"""Bounded cofactor screen for the exact reader configuration in L-meta-4038."""

from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import json
import random
import re
import subprocess
import time


EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7),
         (3, 8), (4, 9), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]
MINOR = tuple(sorted(tuple(sorted((a-1, b-1))) for a,b in EDGES if a and b))
NEW_SINGLETONS = (0, 3, 4)
GATE = re.compile(r'⟨\s*(?:[A-Za-z0-9_.]+)?\.(and|or|not)\s*,\s*\[([\d,\s]*)\]\s*⟩')
SCRATCH = Path(__file__).resolve().parent
OUTSIDE = Path('pequalnp-proofs/lean/PEqualNP/Outside')


def inputs(n):
    return [sum(1 << row for row in range(1 << n) if row >> i & 1) for i in range(n)]


STOCK = inputs(9)
FULL = (1 << 512) - 1
MINOR_GOAL = 0
for u, v in MINOR:
    MINOR_GOAL |= STOCK[u] & STOCK[v]
ONE_GOAL = MINOR_GOAL
for u in NEW_SINGLETONS:
    ONE_GOAL |= STOCK[u]


def apply(g, read, full):
    op, children = g
    if op == 'and':
        a = full
        for child in children:
            a &= read(child)
        return a
    if op == 'or':
        a = 0
        for child in children:
            a |= read(child)
        return a
    assert op == 'not'
    return full ^ (read(children[0]) if children else 0)


def evaluate(gates, stock, full):
    wires = list(stock)
    for gate in gates:
        wires.append(apply(gate, wires.__getitem__, full))
    return wires


def live(gates):
    ancestors = {9 + len(gates) - 1}
    for i in range(len(gates)-1, -1, -1):
        if 9+i in ancestors:
            op, children = gates[i]
            ancestors.update(children[:1] if op == 'not' else children)
    return all(9+i in ancestors for i in range(len(gates)))


def stars(rng):
    assignments = list(c for c in product(*MINOR) if len(set(c)) == 5)
    assert len(assignments) == 12
    while True:
        for centers in assignments:
            bags = defaultdict(list)
            for (a, b), c in zip(MINOR, centers):
                bags[c].append(b if c == a else a)
            gates = []

            def gate(op, a, b):
                gates.append((op, tuple(sorted((a, b)))))
                return 9 + len(gates) - 1

            order = list(bags)
            rng.shuffle(order)
            terms = []
            for c in order:
                neighbors = bags[c]
                rng.shuffle(neighbors)
                out = neighbors[0]
                for neighbor in neighbors[1:]:
                    out = gate('or', out, neighbor)
                terms.append(gate('and', c, out))
            while len(terms) > 1:
                i, j = sorted(rng.sample(range(len(terms)), 2), reverse=True)
                a, b = terms.pop(i), terms.pop(j)
                terms.append(gate('or', a, b))
            assert len(gates) == 16
            yield tuple(gates)


def rename_base(gates, edges):
    expected_degree = [sum(i in edge for edge in MINOR) for i in range(9)]
    got_degree = [sum(i in edge for edge in edges) for i in range(9)]
    if sorted(expected_degree) != sorted(got_degree):
        return
    groups = sorted(set(expected_degree))
    old_groups = [[i for i,d in enumerate(got_degree) if d == j] for j in groups]
    images = [list(permutations(i for i,d in enumerate(expected_degree) if d == j)) for j in groups]
    for candidate in product(*images):
        mapping = list(range(25))
        for old, new in zip(old_groups, candidate):
            for i, j in zip(old, new):
                mapping[i] = j
        if tuple(sorted(tuple(sorted((mapping[a],mapping[b]))) for a,b in edges)) == MINOR:
            yield tuple((op, tuple(mapping[i] for i in children)) for op,children in gates)


def donors(deadline):
    proc = subprocess.run(['rg','-li','HasCircuitSize 9|Petersen.*(minus|vertex|minor)', str(OUTSIDE),
                           '-g','*.lean'],text=True,capture_output=True,timeout=4)
    for raw in proc.stdout.splitlines():
        if time.monotonic() >= deadline:
            return
        path = Path(raw)
        source = path.read_text()
        chunks, group, end = [], [], -1
        for match in GATE.finditer(source):
            if end >= 0 and source[end:match.start()].strip() != ',':
                chunks.append(group)
                group = []
            children = tuple(map(int, re.findall(r'\d+',match[2])))
            group.append((match[1], children))
            end = match.end()
        if group:
            chunks.append(group)
        for group in chunks:
            if not 12 <= len(group) <= 16:
                continue
            if not all(len(children) <= 2 and all(j < 9+i for j in children)
                       for i, (_, children) in enumerate(group)):
                continue
            goal = evaluate(group, STOCK, FULL)[-1]
            edges = tuple((a,b) for a,b in combinations(range(9),2)
                          if goal >> ((1 << a) | (1 << b)) & 1)
            if len(edges) != len(MINOR):
                continue
            for gates in rename_base(group, edges):
                if evaluate(gates, STOCK, FULL)[-1] == MINOR_GOAL:
                    yield path.stem, gates


def variants(gates, rng):
    values = evaluate(gates, STOCK, FULL)
    assert values[-1] == MINOR_GOAL
    choices = []
    for i, original in enumerate(gates):
        target = 9 + i
        alternative = values[:target] + [FULL ^ values[target]]
        for gate in gates[i+1:]:
            alternative.append(apply(gate, alternative.__getitem__, FULL))
        sensitivity = alternative[-1] ^ MINOR_GOAL
        replacement = [(('not',(a,)), FULL ^ values[a]) for a in range(target)]
        for a,b in combinations(range(target),2):
            replacement.append((('and',(a,b)), values[a] & values[b]))
            replacement.append((('or',(a,b)), values[a] | values[b]))
        for gate, pattern in replacement:
            if gate == original or (pattern ^ values[target]) & sensitivity:
                continue
            changed = gates[:i] + (gate,) + gates[i+1:]
            if live(changed):
                choices.append(changed)
    rng.shuffle(choices)
    return choices


def masks(ports):
    result = [0]
    for index in ports:
        result += [prior | 1 << index for prior in result]
    return result[1:]


def packed_uses(gates):
    uses = defaultdict(list)
    for i, (op, children) in enumerate(gates):
        for j, child in enumerate(children[:1] if op == 'not' else children):
            uses[child].append(2*i+j)
    uses[9+len(gates)-1].append(2*len(gates))
    return uses


def override_eval(gates, force_true, force_false):
    wires = list(STOCK)
    for i, (op, children) in enumerate(gates):
        vals = []
        for j, child in enumerate(children[:1] if op == 'not' else children):
            at = 1 << (2*i+j)
            vals.append(FULL if at & force_true else 0 if at & force_false else wires[child])
        if op == 'not':
            w = FULL ^ (vals[0] if vals else 0)
        elif len(vals) == 2:
            w = vals[0] & vals[1] if op == 'and' else vals[0] | vals[1]
        else:
            w = vals[0] if vals else FULL if op == 'and' else 0
        wires.append(w)
    at = 1 << (2*len(gates))
    return FULL if at & force_true else 0 if at & force_false else wires[-1]


def graft_screen(gates, stats):
    uses = packed_uses(gates)
    all_modes = [(source, choices, sum(1 << i for i in choices)) for source,choices in uses.items()]
    monotone = all(op != 'not' for op,_ in gates)
    zero_modes = [(source, cut) for source, choices, _ in all_modes for cut in masks(choices)]
    zero_modes.append((0,0))
    for u, ports, largest in all_modes:
        if monotone and ONE_GOAL & ~override_eval(gates, largest, 0):
            continue
        for promote in masks(ports):
            if monotone and ONE_GOAL & ~override_eval(gates, promote, 0):
                continue
            for v, cut in zero_modes:
                if promote & cut:
                    continue
                stats['tested'] += 1
                if override_eval(gates,promote,cut) == ONE_GOAL:
                    return (u,promote,v,cut)
    return None


def materialize(gates, graft):
    u, promote, v, cut = graft
    controls = [(u, promote,'or',0),(v,cut,'and',10)]
    old_to_new = [i+1 for i in range(9)]
    result, signal = [], {}
    for i in range(len(gates)+1):
        for j,(wire, ports, op, literal) in enumerate(controls):
            earliest = (ports & -ports).bit_length()-1 if ports else 2*len(gates)
            if earliest // 2 == i:
                signal[j] = 11+len(result)
                result.append((op, (literal,old_to_new[wire])))
        if i == len(gates):
            break
        op, children = gates[i]
        selected = []
        for j,child in enumerate(children):
            at = 1 << (2*i+j)
            selected.append(signal[0] if at & promote else signal[1] if at & cut else old_to_new[child])
        old_to_new.append(11+len(result))
        result.append((op,tuple(selected)))
    at = 1 << (2*len(gates))
    out = signal[0] if at & promote else signal[1] if at & cut else old_to_new[-1]
    while len(result) < 18:
        result.append(('or',(1,2)))
    assert len(result) == 18
    return result,out


def verify(gates, out):
    r, = [i for i,(op,children) in enumerate(gates)
          if 0 in (children[:1] if op == 'not' else children)]
    s, = [i for i,(op,children) in enumerate(gates)
          if 10 in (children[:1] if op == 'not' else children)]
    assert r != s and gates[r][0] == 'or' and gates[s][0] == 'and'
    assert len(gates) == 18
    assert all(op in ('and','or','not') and len(ch) <= 2 and all(w < 11+i for w in ch)
               for i,(op,ch) in enumerate(gates))
    for row in range(1024):
        raw = [bool(row >> i & 1) for i in range(10)]
        data = raw + [not raw[0]]
        data = evaluate(gates, data, True)
        assert bool(data[out]) == any(raw[a] and raw[b] for a,b in EDGES)
    return r,s


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds',type=int,default=8)
    args = parser.parse_args()
    deadline = time.monotonic() + args.seconds
    rng = random.Random(4038)
    stats = dict(tested=0,donors=0,variants=0,roots=0)
    seen = set()

    def check(base, source):
        hit = graft_screen(base,stats)
        if hit is None:
            return False
        gates,out = materialize(base,hit)
        r,s = verify(gates,out)
        witness = dict(gates=gates,output=out,readers=[r,s],source=source,stats=stats)
        (SCRATCH/'L-meta-4038.graft.witness.json').write_text(json.dumps(witness,indent=2)+'\n')
        print(json.dumps(witness),flush=True)
        return True

    for source,base in donors(deadline):
        if base in seen:
            continue
        seen.add(base)
        stats['donors'] += 1
        if check(base, source):
            return
    for start in stars(rng):
        if time.monotonic() >= deadline:
            break
        stats['roots'] += 1
        for base in variants(start,rng):
            if time.monotonic() >= deadline:
                break
            if base in seen:
                continue
            seen.add(base)
            stats['variants'] += 1
            if check(base,'semantic one-gate variant of a vertex-star optimum'):
                return
    print(json.dumps(stats),flush=True)


if __name__ == '__main__':
    main()
