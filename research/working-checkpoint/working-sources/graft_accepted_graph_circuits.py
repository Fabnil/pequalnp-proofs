"""Reuse optimal seven-input cofactors of accepted graph circuit witnesses."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from graft_graph_witness import evaluate, graft, graph_mask, input_masks, variants, vertex_maps
from scan_graph_restrictions import FOLDER, canonical


GATE = r'⟨\s*(?:[A-Za-z0-9_.]+)?\.(and|or)\s*,\s*\[\s*(\d+)\s*,\s*(\d+)\s*\]\s*⟩'
GATE_LIST = re.compile(r'\[\s*' + GATE + r'(?:\s*,\s*' + GATE + r'){7,14}\s*\]')
INPUTS = {n: input_masks(n) for n in (7, 8)}


def read_circuits():
    paths = subprocess.check_output(['rg', '-l', '-g', 'L_meta_*.lean', r'⟨\s*(?:[A-Za-z0-9_.]+)?\.(and|or)\s*,\s*\[\s*\d+', FOLDER], text=True)
    seen = set()
    for raw_path in paths.splitlines():
        path = Path(raw_path)
        source = path.read_text()
        for item in GATE_LIST.finditer(source):
            gates = tuple((op, int(a), int(b)) for op, a, b in re.findall(GATE, item[0]))
            if gates not in seen:
                seen.add(gates)
                yield gates, path.stem


def graph_from_circuit(gates, n):
    if any(max(a, b) >= n+i for i, (_, a, b) in enumerate(gates)):
        return None
    f = evaluate(gates, INPUTS[n])[-1]
    edges = tuple((a, b) for a, b in combinations(range(n), 2) if f >> (1 << a | 1 << b) & 1)
    if edges and f == graph_mask(edges, INPUTS[n]):
        return edges
    return None


def restrict(gates, vertex):
    old_to_new = [i if i < vertex else i-1 for i in range(8)]
    old_to_new[vertex] = -1
    code = []
    memo = {}
    for op, a, b in gates:
        a, b = sorted((old_to_new[a], old_to_new[b]))
        if a == b:
            result = a
        elif a == -1:
            result = -1 if op == 'and' else b
        else:
            key = op, a, b
            if key not in memo:
                memo[key] = 7 + len(code)
                code.append(key)
            result = memo[key]
        old_to_new.append(result)
    output = old_to_new[-1]
    if output < 7:
        return ()
    live = {output}
    for i in range(len(code)-1, -1, -1):
        if 7+i in live:
            live.update(code[i][1:])
    remap = {i: i for i in range(7)}
    result = []
    for i, (op, a, b) in enumerate(code, 7):
        if i in live:
            remap[i] = 7 + len(result)
            result.append((op, remap[a], remap[b]))
    return tuple(result)


def rename(gates, n, mapping):
    return tuple((op, *sorted((mapping[a] if a<n else a, mapping[b] if b<n else b)))
                 for op, a, b in gates)


def cases_for(records):
    cases = defaultdict(lambda: defaultdict(list))
    for row in records:
        edges = [tuple(edge) for edge in row['edges']]
        for vertex in row['constrained']:
            minor = row['lowers'][str(vertex)]
            base = canonical(7, tuple(map(tuple, minor['edges'])))[0]
            expected = graph_mask(base, INPUTS[7])
            remaining = set(range(8))-{vertex}
            induced = {edge for edge in edges if vertex not in edge}
            neighbors = {b if a == vertex else a for a, b in edges if vertex in (a, b)}
            for mapping in vertex_maps(base, induced, remaining):
                enabled = expected
                for index, w in enumerate(mapping):
                    if w in neighbors:
                        enabled |= INPUTS[7][index]
                cases[base][enabled].append((row, vertex, mapping))
    return cases


def donors_for(cases, upper):
    accepted = defaultdict(dict)
    degree_sequences = {tuple(sorted(sum(i in e for e in base) for i in range(7))) for base in cases}

    def key(edges):
        degree = tuple(sorted(sum(i in e for e in edges) for i in range(7)))
        return canonical(7, edges) if degree in degree_sequences else (None, None)

    def record(base, labels, gates, origin):
        if base not in cases or len(gates) != upper[base]:
            return
        accepted[base].setdefault(rename(gates, 7, labels), origin)

    for gates, path in read_circuits():
        small = graph_from_circuit(gates, 7)
        if small:
            base, labels = key(small)
            record(base, labels, gates, path)
        wide = graph_from_circuit(gates, 8)
        if wide:
            for pinned in range(8):
                edges = tuple((a-int(a>pinned), b-int(b>pinned)) for a, b in wide if pinned not in (a, b))
                base, labels = key(edges)
                if base not in cases:
                    continue
                cofactor = restrict(gates, pinned)
                record(base, labels, cofactor, f'{path}, input {pinned} fixed to 0')
    return accepted


def try_grafts(gates, cases):
    consumers = defaultdict(list)
    for index, (_, a, b) in enumerate(gates):
        consumers[a].append((index, 0))
        consumers[b].append((index, 1))
    high = (1 << 128) - 1
    for peer, reading in consumers.items():
        for size in range(1, len(reading)+1):
            for selected in combinations(reading, size):
                output = evaluate(gates, INPUTS[7], dict.fromkeys(selected, high))[-1]
                for item in cases.get(output, ()):
                    row, vertex, mapping = item
                    yield row, vertex, graft(gates, peer, selected, vertex, mapping)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('records', type=Path)
    parser.add_argument('results', type=Path)
    parser.add_argument('--exclude', nargs='*', default=[])
    args = parser.parse_args()
    records = [r for r in json.loads(args.records.read_text())
               if r['id'] not in args.exclude and r['strongest']+1 == r['lower']]
    cases = cases_for(records)
    upper = {base: next(iter(masks.values()))[0][0]['strongest'] for base, masks in cases.items()}
    donors = donors_for(cases, upper)
    print(f'{len(cases)} needed cofactors; {sum(map(len, donors.values()))} optimal donor circuits', flush=True)
    solved = set()
    found = []
    for base, bank in donors.items():
        for original, origin in bank.items():
            local = {m: entries for m, entries in cases[base].items() if any(c[0]['id'] not in solved for c in entries)}
            if not local:
                break
            for modified in variants(original, INPUTS[7], 12, 1):
                for row, pinned, witness in try_grafts(modified, local):
                    if row['id'] in solved:
                        continue
                    expectation = graph_mask(row['edges'], INPUTS[8])
                    assert len(witness) == row['lower'] and evaluate(witness, INPUTS[8])[-1] == expectation
                    solved.add(row['id'])
                    found.append(dict(row, witness=witness, witness_size=len(witness), witness_origin=origin, grafted_input=pinned))
                    args.results.write_text(json.dumps(found, indent=2) + '\n')
                    print(row['id'], 'EXACT', len(witness), 'via', origin, flush=True)


if __name__ == '__main__':
    main()
