"""Synthesize small monotone edge circuits from maximal independent sets."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import re
import shutil
import subprocess

from construct_graph_upper import bits, subsets
from graft_graph_witness import evaluate, graph_mask, input_masks


WIDTH = 8
UNIVERSE = (1 << WIDTH) - 1


def cover_masks(edges):
    pairs = [1 << i | 1 << j for i, j in edges]
    independent = {m for m in range(UNIVERSE + 1) if all(pair & m != pair for pair in pairs)}
    return sorted(UNIVERSE ^ m for m in independent
                  if all(m | (1 << i) not in independent for i in bits(UNIVERSE ^ m)))


def join_output(gates, wires):
    current = wires[0]
    for operand in wires[1:]:
        gates.append(('and', current, operand))
        current = WIDTH + len(gates) - 1
    return gates


def shared_unions(masks, randomizer):
    terms = [set(bits(mask)) for mask in masks]
    values = [1 << i for i in range(WIDTH)]
    index = {value: i for i, value in enumerate(values)}
    gates = []
    while any(len(term) > 1 for term in terms):
        uses = Counter(pair for term in terms for pair in combinations(sorted(term), 2))
        def score(pair):
            common = values[pair[0]] | values[pair[1]]
            return uses[pair] + int(common in index)
        best = max(score(pair) for pair in uses)
        a, b = randomizer.choice([pair for pair in uses if score(pair) == best])
        combined = values[a] | values[b]
        if combined not in index:
            index[combined] = len(values)
            values.append(combined)
            gates.append(('or', a, b))
        ref = index[combined]
        for term in terms:
            if a in term and b in term:
                term.difference_update((a, b))
                term.add(ref)
    return join_output(gates, [next(iter(term)) for term in terms])


def exact_unions(masks, budget, solver, seconds):
    if budget < sum(m & (m-1) != 0 for m in masks):
        return None
    all_masks = sorted({u for m in masks for u in subsets(m) if u & (u-1)})
    names = {mask: f'u{mask}' for mask in all_masks}
    choices = {}
    for mask in all_masks:
        proper = [p for p in subsets(mask) if p != mask]
        choices[mask] = [(a, b) for a, b in combinations(proper, 2) if a | b == mask]

    atom = lambda m: names.get(m, 'true')
    query = ['(set-option :produce-models true)']
    query += [f'(declare-const {var} Bool)' for var in names.values()]
    query += [f'(assert {atom(mask)})' for mask in masks]
    for m, ways in choices.items():
        disjuncts = ' '.join(f'(and {atom(a)} {atom(b)})' for a, b in ways)
        query.append(f'(assert (=> {atom(m)} (or {disjuncts})))')
    listing = ' '.join(names.values())
    query += [f'(assert ((_ at-most {budget}) {listing}))', '(check-sat)', f'(get-value ({listing}))']
    result = subprocess.run([solver, '-in', f'-T:{seconds}'], input='\n'.join(query) + '\n',
                            capture_output=True, text=True, timeout=seconds + 3)
    if result.stdout.splitlines()[:1] != ['sat']:
        return None
    selected = {int(m) for m in re.findall(r'\(u(\d+) true\)', result.stdout)}
    gates = []
    wire = {1 << i: i for i in range(WIDTH)}
    for m in sorted(selected):
        a, b = next((a, b) for a, b in choices[m] if a in wire and b in wire)
        wire[m] = WIDTH + len(gates)
        gates.append(('or', wire[a], wire[b]))
    return join_output(gates, [wire[mask] for mask in masks])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('known_bounds', type=Path)
    parser.add_argument('results', type=Path)
    parser.add_argument('--limit', type=int, default=12)
    args = parser.parse_args()
    rows = json.loads(args.known_bounds.read_text())
    rows.sort(key=lambda item: item['lower'], reverse=True)
    rng = random.Random(27112026)
    test = input_masks(WIDTH)
    solver = shutil.which('z3')
    solver_calls = 0
    proved = []
    upper = []
    for row in rows:
        masks = cover_masks(row['edges'])
        gates = min((shared_unions(masks, rng) for _ in range(20)), key=len)
        if solver and row['lower'] < len(gates) <= row['lower'] + 2 and solver_calls < args.limit:
            solver_calls += 1
            exact = exact_unions(masks, row['lower'] - len(masks) + 1, solver, 3)
            if exact is not None:
                gates = exact
        assert evaluate(gates, test)[-1] == graph_mask(row['edges'], test)
        result = dict(row, witness=gates, witness_size=len(gates))
        upper.append(result)
        print(row['id'], row['lower'], len(gates), 'EXACT' if len(gates) == row['lower'] else '', flush=True)
        if len(gates) == row['lower']:
            proved.append(result)
            args.results.write_text(json.dumps(proved, indent=2) + '\n')
    args.results.with_name(args.results.stem + '.upper.json').write_text(json.dumps(upper) + '\n')


if __name__ == '__main__':
    main()
