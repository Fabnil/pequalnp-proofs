"""Recombine intermediate wires into two small cones for the graph output."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
import random

from construct_graph_upper import exact_cover
from graft_graph_witness import evaluate, graph_mask, input_masks
from repair_small_graph_circuits import tests, variants


WIDTH = 8


def dependencies(gates):
    masks = [0] * WIDTH
    for index, (_, a, b) in enumerate(gates):
        masks.append(masks[a] | masks[b] | (1 << index))
    return masks


def small_operands(gates, inputs, target, universe, limit):
    values = evaluate(gates, inputs)
    deps = dependencies(gates)
    negative = universe ^ target
    choices = ({}, {})

    def keep(formula, value, mask, fresh):
        if bin(mask).count('1') + fresh >= limit:
            return
        if value & negative == 0:
            entry = choices[0].setdefault(value, [])
        elif value & target == target:
            entry = choices[1].setdefault(value & negative, [])
        else:
            return
        if any(old_mask & mask == old_mask and old_fresh <= fresh for old_mask, old_fresh, _ in entry):
            return
        entry[:] = [old for old in entry if not (mask & old[0] == mask and fresh <= old[1])]
        entry.append((mask, fresh, formula))

    available = range(len(values) - 1)
    for a in available:
        keep(a, values[a], deps[a], 0)
    for a, b in combinations(available, 2):
        mask = deps[a] | deps[b]
        both, either = values[a] & values[b], values[a] | values[b]
        keep(('and', a, b), both, mask, 1)
        keep(('or', a, b), either, mask, 1)
        if bin(mask).count('1') + 2 >= limit:
            continue
        for c in available:
            shared = mask | deps[c]
            if c != a and c != b:
                keep(('and', ('or', a, b), c), either & values[c], shared, 2)
                keep(('or', ('and', a, b), c), both | values[c], shared, 2)
            if b < c:
                keep(('and', ('and', a, b), c), both & values[c], shared, 2)
                keep(('or', ('or', a, b), c), either | values[c], shared, 2)
    return choices


def combine(choices, target, limit):
    if target in choices[0]:
        return choices[0][target][0][2]
    for operation, masks in zip(('or', 'and'), choices):
        for a, b in combinations(masks, 2):
            enough = a | b == target if operation == 'or' else a & b == 0
            if not enough:
                continue
            for left, x, fst in masks[a]:
                for right, y, snd in masks[b]:
                    if bin(left | right).count('1') + x + y + 1 <= limit:
                        return operation, fst, snd
    return None


def emit(gates, formula):
    result = []
    emitted = {w: w for w in range(WIDTH)}

    def visit(expr):
        if expr in emitted:
            return emitted[expr]
        op, a, b = gates[expr - WIDTH] if isinstance(expr, int) else expr
        left, right = visit(a), visit(b)
        wire = WIDTH + len(result)
        result.append((op, left, right))
        emitted[expr] = wire
        return wire

    visit(formula)
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bounds', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--min-lower', type=int, default=14)
    args = parser.parse_args()
    rows = json.loads(args.bounds.read_text())
    rows = [row for row in rows if row['lower'] >= args.min_lower]
    rows.sort(key=lambda row: (-row['lower'], row['id']))
    full_inputs = input_masks(WIDTH)
    rng = random.Random(42299)
    found = []
    for row in rows:
        goal = row['lower']
        initial, size = exact_cover(row['edges'], goal, rng, 220)
        if initial is None or size > goal + 2:
            print(row['id'], 'initial size', size, flush=True)
            continue
        inputs, target, universe = tests(row['edges'])
        for gates in variants(tuple(initial), full_inputs, 18, 3):
            formula = combine(small_operands(gates, inputs, target, universe, goal), target, goal)
            if formula is not None:
                new = emit(gates, formula)
                assert len(new) <= goal and evaluate(new, full_inputs)[-1] == graph_mask(row['edges'], full_inputs)
                found.append(dict(row, witness=new, witness_size=len(new)))
                args.output.write_text(json.dumps(found, indent=2) + '\n')
                print(row['id'], 'EXACT', len(new), flush=True)
                break
        else:
            print(row['id'], 'no recombination', flush=True)


if __name__ == '__main__':
    main()
