"""Remove a gate and resynthesize one other gate of a small monotone circuit."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import random

from construct_graph_cnf import cover_masks
from construct_graph_upper import exact_cover
from graft_graph_witness import evaluate, graph_mask, input_masks, variants


WIDTH = 8


def tests(edges):
    positive = [1 << a | 1 << b for a, b in edges]
    negative = [255 ^ mask for mask in cover_masks(edges)]
    rows = positive + negative
    inputs = [sum(1 << j for j, row in enumerate(rows) if row >> i & 1) for i in range(WIDTH)]
    return inputs, (1 << len(positive)) - 1, (1 << len(rows)) - 1


def ancestors(gates):
    cones = [0] * WIDTH
    for i, (_, a, b) in enumerate(gates, WIDTH):
        cones.append((1 << i) | cones[a] | cones[b])
    return cones


def compact(gates, removed=-1, alias=-1):
    code = []
    resolved = {i: i for i in range(WIDTH)}
    intern = {}

    def visit(wire):
        if wire in resolved:
            return resolved[wire]
        if wire == removed:
            return visit(alias)
        op, a, b = gates[wire-WIDTH]
        a, b = sorted((visit(a), visit(b)))
        if a == b:
            result = a
        else:
            key = op, a, b
            if key not in intern:
                intern[key] = WIDTH + len(code)
                code.append(key)
            result = intern[key]
        resolved[wire] = result
        return result

    output = visit(WIDTH + len(gates) - 1)
    return tuple(code), output


def repair(gates, inputs, target, full):
    values = evaluate(gates, inputs)
    out = values[-1]
    if out == target:
        return gates
    for i, old in enumerate(gates, WIDTH):
        selector = values[i]
        alternate = evaluate(gates[i-WIDTH+1:], values[:i] + [full ^ selector])[-1]
        zero = (out & ~selector) | (alternate & selector)
        one = (out & selector) | (alternate & ~selector)
        if zero & ~target or target & ~one:
            continue
        must_be_one = target & ~zero
        must_be_zero = one & ~target
        for a, b in combinations(range(i), 2):
            for op, value in (('and', values[a] & values[b]), ('or', values[a] | values[b])):
                if value & must_be_one != must_be_one or value & must_be_zero:
                    continue
                if (op, a, b) != old:
                    candidate = gates[:i-WIDTH] + ((op, a, b),) + gates[i-WIDTH+1:]
                    return compact(candidate)[0]
    return None


def eliminate(gates, test):
    cones = ancestors(gates)
    origin = WIDTH + len(gates)
    checked = set()
    for i in range(WIDTH, origin):
        for alias in range(origin):
            if alias == i or cones[alias] >> i & 1:
                continue
            candidate, out = compact(gates, i, alias)
            if out < WIDTH or candidate in checked:
                continue
            checked.add(candidate)
            answer = repair(candidate, *test)
            if answer:
                return answer
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('records', type=Path)
    parser.add_argument('known_sizes', type=Path)
    parser.add_argument('found', type=Path)
    parser.add_argument('--variants', type=int, default=8)
    parser.add_argument('--limit', type=int, default=24)
    args = parser.parse_args()
    near = {words[0] for row in args.known_sizes.read_text().splitlines()
            if len(words := row.split()) == 3 and words[2].isdigit() and int(words[2]) == int(words[1]) + 1}
    records = [row for row in json.loads(args.records.read_text()) if row['id'] in near]
    records.sort(key=lambda row: (-row['lower'], int(row['id'].rsplit('-', 1)[-1])))
    inputs = input_masks(WIDTH)
    rng = random.Random(32886)
    results = []
    for row in records[:args.limit]:
        target = graph_mask(row['edges'], inputs)
        allowed = row['lower']
        gates, size = exact_cover(row['edges'], allowed, rng, 260)
        if size > allowed + 1:
            print(row['id'], 'initial size', size, flush=True)
            continue
        initial, _ = compact(tuple(gates))
        candidate = initial if len(initial) <= allowed else None
        if candidate is None:
            test = tests(row['edges'])
            for restart in variants(initial, inputs, args.variants, 2):
                candidate = eliminate(restart, test)
                if candidate:
                    break
        if candidate:
            assert len(candidate) <= allowed and evaluate(candidate, inputs)[-1] == target
            results.append(dict(row, witness=candidate, witness_size=len(candidate)))
            args.found.write_text(json.dumps(results, indent=2) + '\n')
            print(row['id'], 'EXACT', len(candidate), flush=True)
        else:
            print(row['id'], 'no repair', flush=True)


if __name__ == '__main__':
    main()
