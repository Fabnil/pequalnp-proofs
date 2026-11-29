import argparse
from collections import defaultdict, deque
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re


def input_masks(n):
    return [sum(1 << row for row in range(1 << n) if row >> i & 1) for i in range(n)]


def evaluate(circuit, inputs, redirected=()):
    values = list(inputs)
    if not redirected:
        for op, a, b in circuit:
            values.append((values[a] & values[b]) if op == 'and' else (values[a] | values[b]))
        return values
    for index, (op, a, b) in enumerate(circuit):
        va = values[a] | redirected.get((index, 0), 0)
        vb = values[b] | redirected.get((index, 1), 0)
        values.append((va & vb) if op == 'and' else (va | vb))
    return values


def graph_mask(edges, inputs):
    result = 0
    for a, b in edges:
        result |= inputs[a] & inputs[b]
    return result


def vertex_maps(base, target, remaining):
    degree = [sum(v in edge for edge in base) for v in range(7)]
    candidates = [tuple(w for w in remaining if sum(w in edge for edge in target) == d) for d in degree]
    groups = {d: [v for v, dv in enumerate(degree) if d == dv] for d in set(degree)}
    if any(len(group) != len(candidates[group[0]]) for group in groups.values()):
        return
    choices = [tuple(permutations(candidates[group[0]])) for group in groups.values()]
    for group_images in product(*choices):
        mapping = [None] * 7
        for group, images in zip(groups.values(), group_images):
            for v, w in zip(group, images):
                mapping[v] = w
        if {tuple(sorted((mapping[a], mapping[b]))) for a, b in base} == target:
            yield mapping


def load_donor(path):
    source = path.read_text()
    target = re.search(r'^theorem final_base : (.*)$', source, re.M)[1]
    edges = {tuple(sorted(map(int, edge))) for edge in re.findall(r'\(x (\d) && x (\d)\)', target)}
    lower = int(re.search(r'→ (\d+) ≤ t', target)[1])
    gates = re.search(r'^def monoGates .*:= (.*)$', source, re.M)[1]
    circuit = tuple((op, min(int(a), int(b)), max(int(a), int(b)))
                    for op, a, b in re.findall(r'GateOp\.(and|or), \[(\d+), (\d+)\]', gates))
    output = int(re.search(r'theorem mono_eval[^\n]*\n[^\n]*⟨monoGates, (\d+)⟩', source)[1])
    assert len(circuit) == lower and output == 7 + lower - 1
    assert evaluate(circuit, input_masks(7))[-1] == graph_mask(edges, input_masks(7))
    return edges, circuit


def variants(circuit, inputs, limit, max_depth):
    n = len(inputs)
    universe = (1 << (1 << n)) - 1
    pending = deque([(circuit, 0)])
    seen = {circuit}
    for _ in range(limit):
        if not pending:
            break
        gates, depth = pending.popleft()
        yield gates
        if depth >= max_depth or len(seen) >= 4 * limit:
            continue
        values = evaluate(gates, inputs)
        target = values[-1]
        for k, gate in enumerate(gates):
            index = n + k
            inverted = values[:index] + [values[index] ^ universe]
            changed = evaluate(gates[k+1:], inverted)[-1] ^ target
            for a, b in combinations(range(index), 2):
                for op, new in (('and', values[a] & values[b]), ('or', values[a] | values[b])):
                    if (op, a, b) == gate or (new ^ values[index]) & changed:
                        continue
                    alternative = gates[:k] + ((op, a, b),) + gates[k+1:]
                    if alternative not in seen:
                        seen.add(alternative)
                        pending.append((alternative, depth + 1))


def graft(gates, source, chosen, removed, mapping):
    insert = min(i for i, _ in chosen)
    def index(old):
        if old < 7:
            return mapping[old]
        return old + 1 + int(old - 7 >= insert)
    result = []
    changed = set(chosen)
    for i, (op, a, b) in enumerate(gates):
        if i == insert:
            result.append(('or', index(source), removed))
        left = 8 + insert if (i, 0) in changed else index(a)
        right = 8 + insert if (i, 1) in changed else index(b)
        result.append((op, left, right))
    return result


def run(board, donors, limit, depth, result_path):
    inputs = input_masks(7)
    inputs8 = input_masks(8)
    universe = (1 << 128) - 1
    offers = []
    for row in json.loads(board.read_text())['gaps']:
        if row['offerable'] and row['title'].startswith('At fan-in two, one NOT gate saves nothing on edges '):
            edges = {tuple(sorted(map(int, pair))) for pair in re.findall(r'(\d+)-(\d+)', row['title'])}
            if edges and max(max(pair) for pair in edges) == 7:
                offers.append((row['id'], edges))
    all_found = []
    found_ids = set()
    for donor in donors:
        base, circuit = load_donor(donor)
        # Group isomorphisms giving the same enabled cofactor; test it only once.
        cases = defaultdict(list)
        f0 = graph_mask(base, inputs)
        for gap_id, edges in offers:
            for u in range(8):
                remaining = set(range(8)) - {u}
                induced = {edge for edge in edges if u not in edge}
                if len(induced) != len(base) or not (set(range(8)) == {v for e in edges for v in e}):
                    continue
                neighbors = {b if a == u else a for a, b in edges if u in (a, b)}
                for mapping in vertex_maps(base, induced, remaining):
                    f1 = f0
                    for i, w in enumerate(mapping):
                        if w in neighbors:
                            f1 |= inputs[i]
                    if all(case[0] != gap_id for case in cases[f1]):
                        cases[f1].append((gap_id, edges, u, mapping))
        print(f'{donor.stem}: {len(cases)} distinct enabled cofactors', flush=True)
        for gates in variants(circuit, inputs, limit, depth):
            if not cases:
                break
            consumers = defaultdict(list)
            for index, (_, a, b) in enumerate(gates):
                consumers[a].append((index, 0))
                consumers[b].append((index, 1))
            for source, uses in consumers.items():
                for count in range(1, len(uses) + 1):
                    for selected in combinations(uses, count):
                        f1 = evaluate(gates, inputs, dict.fromkeys(selected, universe))[-1]
                        for gap_id, edges, u, mapping in cases.pop(f1, ()):
                            if gap_id in found_ids:
                                continue
                            result = graft(gates, source, selected, u, mapping)
                            assert evaluate(result, inputs8)[-1] == graph_mask(edges, inputs8)
                            entry = dict(id=gap_id, donor=donor.stem, removed=u, mapping=mapping,
                                         witness=result, num_gates=len(result), edges=sorted(edges))
                            all_found.append(entry)
                            found_ids.add(gap_id)
                            print(json.dumps(entry), flush=True)
                            result_path.write_text(json.dumps(all_found, indent=2) + '\n')
        print(f'{donor.stem}: {len(cases)} cofactors still open', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('board', type=Path)
    parser.add_argument('result', type=Path)
    parser.add_argument('donors', nargs='+', type=Path)
    parser.add_argument('--limit', type=int, default=1600)
    parser.add_argument('--depth', type=int, default=4)
    args = parser.parse_args()
    run(args.board, args.donors, args.limit, args.depth, args.result)


if __name__ == '__main__':
    main()
