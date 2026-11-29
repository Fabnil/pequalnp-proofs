"""Extend exact five-input witnesses using a don’t-care cofactor formula."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from graft_six_input_gate import ORDERS, VARS, evaluate, reduce_witness, restrict_table, transform
from short_six_input_targets import INPUTS, WORK


def targets(plans):
    indexed = defaultdict(list)
    for row in plans:
        full = row['table']
        for pin in range(6):
            low, high = (restrict_table(full, pin, bit) for bit in (0, 1))
            if low == high:
                continue
            for order, offsets in ORDERS:
                left, right = transform(low, offsets), transform(high, offsets)
                indexed[left].append((row, pin, order, 0, right))
                indexed[right].append((row, pin, order, 1, left))
    return indexed


def samples(gates):
    values = VARS[:]
    for op, a, b in gates:
        left, right = values[a], values[b]
        values.append(left & right if op == 'and' else left | right)
    return values


def suffixes(values, extra):
    seen = set()
    for i, value in enumerate(values):
        if value not in seen:
            seen.add(value)
            yield value, (), i
    if extra == 0:
        return
    added = []
    end = len(values)
    for a, b in combinations(range(end), 2):
        x, y = values[a], values[b]
        for op, value in (('and', x & y), ('or', x | y)):
            if value not in seen:
                seen.add(value)
                gate = (op, a, b)
                added.append((value, gate))
                yield value, (gate,), end
    if extra < 2:
        return
    for value, first in added:
        for i, old in enumerate(values):
            for op, new in (('and', value & old), ('or', value | old)):
                if new not in seen:
                    seen.add(new)
                    yield new, (first, (op, i, end)), end + 1


def lift(base, root, fragment, wire, pin, order, mode):
    rest = [i for i in range(6) if i != pin]
    remap = [rest[i] for i in order]

    def address(i):
        return remap[i] if i < 5 else i + 1

    gates = [(op, address(a), address(b)) for op, a, b in (*base, *fragment)]
    intermediate = len(gates) + 6
    gates.append(('or' if mode else 'and', pin, address(wire)))
    output = len(gates) + 6
    gates.append(('and' if mode else 'or', address(root), intermediate))
    return gates, output


def search(plan_path, out_path, extra_gates=1):
    plans = json.loads(plan_path.read_bytes())
    requests = targets(plans)
    records = json.loads((WORK / 'runs/accepted-six-input-witnesses.json').read_bytes())
    answers = {}
    tested = set()

    def gate_limit(row):
        best = answers.get(row['id'])
        return len(best['circuit']) - 1 if best else row['binary'] + extra_gates

    for source in records:
        for inverted in (False, True):
            witness = source
            if inverted:
                witness = dict(source, circuit=[('or' if op == 'and' else 'and', a, b)
                                                for op, a, b in source['circuit']])
            for omitted in range(6):
                for fixed in (0, 1):
                    reduced = reduce_witness(witness, omitted, fixed)
                    if reduced is None or reduced in tested:
                        continue
                    tested.add(reduced)
                    func, base, root = reduced
                    wanted = [r for r in requests.get(func, ())
                              if len(base) + 2 <= gate_limit(r[0])]
                    if not wanted:
                        continue
                    max_extra = max(gate_limit(r[0]) - len(base) - 2 for r in wanted)
                    options = ({}, {})
                    for v, fragment, outlet in suffixes(samples(base), max_extra):
                        options[0].setdefault(func | v, (fragment, outlet))
                        options[1].setdefault(func & v, (fragment, outlet))
                    for row, pin, order, polarity, goal in wanted:
                        found = options[polarity].get(goal)
                        if found is None:
                            continue
                        suffix, wire = found
                        if len(base) + len(suffix) + 2 > gate_limit(row):
                            continue
                        new, output = lift(base, root, suffix, wire, pin, order, polarity)
                        assert evaluate(new, output, INPUTS) == row['table']
                        entry = dict(row, circuit=new, output=output, cofactor_donor=source['donor'])
                        answers[row['id']] = entry
                        print('Candidate', row['id'], 'binary lower', row['binary'],
                              'witness', len(new), source['donor'], flush=True)
    out_path.write_text(json.dumps(list(answers.values()), indent=2) + '\n')
    print('Unique reduced circuits', len(tested), 'candidates', len(answers), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plans', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--extra-gates', choices=(1, 2), type=int, default=1)
    args = parser.parse_args()
    search(args.plans, args.output, args.extra_gates)
