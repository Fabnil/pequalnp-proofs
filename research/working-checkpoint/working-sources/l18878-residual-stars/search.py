"""Look for the L18878 witness with a prescribed subset of the six stars."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]
STAGE = Path(__file__).resolve().parent
SOLVER = ROOT / '.pnp-local/lean-4.36.0-darwin_aarch64/bin/cadical'
INPUTS = 17
TARGET = 28


def apply_gate(op, left, right):
    return left | right if op == 'or' else left & right


def prefix_gates(fixed, stars, shape):
    gates = []

    def add(op, left, right):
        gates.append((op, left, right))
        return INPUTS + len(gates) - 1

    ends = []
    for center in fixed:
        leaves = stars[center][:]
        leaves[1], leaves[1 + shape] = leaves[1 + shape], leaves[1]
        left = add('or', leaves[0], leaves[1])
        right = add('or', leaves[2], leaves[3])
        ends.append(add('and', center, add('or', left, right)))
    return gates, ends


def projected_inputs(gates, positive, negative):
    rows = positive + negative
    columns = [sum(((row >> i) & 1) << j for j, row in enumerate(rows))
               for i in range(INPUTS)]
    for op, a, b in gates:
        columns.append(apply_gate(op, columns[a], columns[b]))
    positive_mask = (1 << len(positive)) - 1
    signatures = [(col & positive_mask, col >> len(positive)) for col in columns]
    kept = []
    for index, (good, bad) in enumerate(signatures):
        if good == 0:
            continue
        if any((good & gain == good) and (bad & cost == cost)
               and ((gain, cost) != (good, bad) or other < index)
               for other, (gain, cost) in enumerate(signatures)):
            continue
        kept.append(index)
    projected = [sum(((columns[index] >> row) & 1) << wire
                     for wire, index in enumerate(kept)) for row in range(len(rows))]
    yes = set(projected[:len(positive)])
    no = set(projected[len(positive):])
    yes = sorted(p for p in yes if not any(p != q and p & q == q for q in yes))
    no = sorted(p for p in no if not any(p != q and p & q == p for q in no))
    return kept, yes, no


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def variable(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        self.clauses.append(literals)

    def select(self, width):
        choices = [self.variable() for _ in range(width)]
        self.add(*choices)
        for a, b in combinations(choices, 2):
            self.add(-a, -b)
        return choices

    def read_gate(self, choices, width, row, gate_outputs):
        bit = self.variable()
        for index, choice in enumerate(choices):
            if index < width:
                self.add(-choice, bit if row >> index & 1 else -bit)
            else:
                old_bit = gate_outputs[index - width]
                self.add(-choice, -old_bit, bit)
                self.add(-choice, old_bit, -bit)
        return bit

    def value(self, op, left, right):
        out = self.variable()
        self.add(op, -left, -right, out)
        self.add(op, left, -out)
        self.add(op, right, -out)
        self.add(-op, left, right, -out)
        self.add(-op, -left, out)
        self.add(-op, -right, out)
        return out

    def solve(self, path, seconds):
        with path.open('w') as f:
            print(f'p cnf {self.variables} {len(self.clauses)}', file=f)
            for clause in self.clauses:
                print(*clause, 0, file=f)
        run = subprocess.run([str(SOLVER), '-q', '-t', str(seconds), str(path)],
                             capture_output=True, text=True, timeout=seconds + 5)
        if run.returncode == 20:
            return 'UNSAT', None
        if run.returncode == 0 and any(line in ('c UNKNOWN', 's UNKNOWN')
                                       for line in run.stdout.splitlines()):
            return 'TIMEOUT', None
        if run.returncode != 10 or 's SATISFIABLE' not in run.stdout:
            raise RuntimeError(run.stderr[:500] or run.stdout[:500])
        active = {int(v) for line in run.stdout.splitlines() if line.startswith('v ')
                  for v in line.split()[1:] if int(v) > 0}
        return 'SAT', active


def separating_pairs(yes, no):
    differences = {p & ~n for p in yes for n in no}
    return {mask for mask in differences if not any(
        other != mask and other & mask == other for other in differences)}


def synthesise(kept, yes, no, budget, path, seconds, live):
    width = len(kept)
    assert width >= 2
    for i, wire in enumerate(kept):
        if all(row >> i & 1 for row in yes) and all(not row >> i & 1 for row in no):
            return 'SAT', [], wire
    pairs = sorted(separating_pairs(yes, no))
    required = [m.bit_length() - 1 for m in pairs if m and m & (m - 1) == 0]
    if not pairs or pairs[0] == 0 or len(required) > budget + 1:
        return 'UNSAT SUPPORT', None, None
    f = Formula()
    shape = []
    for step in range(budget):
        left = f.select(width + step)
        right = f.select(width + step)
        for a, high in enumerate(left):
            for low in right[:a + 1]:
                f.add(-high, -low)
        shape.append((f.variable(), left, right))
    readers = [[] for _ in range(width + budget - 1)]
    for _, left, right in shape:
        for index, (a, b) in enumerate(zip(left, right)):
            readers[index].extend((a, b))
    for difference in pairs:
        f.add(*(choice for i in range(width) if difference >> i & 1 for choice in readers[i]))
    if live:
        for first, second in zip(shape, shape[1:]):
            # Independent adjacent gates can be put in increasing order of their later operand.
            for index, larger in enumerate(first[2]):
                f.add(-larger, *second[2][index:])
        for use in readers[width:]:
            f.add(*use)
        if len(required) == budget + 1:
            for i in set(range(width)) - set(required):
                for use in readers[i]:
                    f.add(-use)
            for i in required + list(range(width, len(readers))):
                for a, b in combinations(readers[i], 2):
                    f.add(-a, -b)
    for y, rows in ((True, yes), (False, no)):
        for row in rows:
            outputs = []
            for op, left, right in shape:
                a = f.read_gate(left, width, row, outputs)
                b = f.read_gate(right, width, row, outputs)
                outputs.append(f.value(op, a, b))
            f.add(outputs[-1] if y else -outputs[-1])
    status, model = f.solve(path, seconds)
    if model is None:
        return status, None, None
    return status, [('or' if op in model else 'and',
                     next(i for i, var in enumerate(left) if var in model),
                     next(i for i, var in enumerate(right) if var in model))
                    for op, left, right in shape], None


def complete(prefix, ends, kept, suffix, direct, tests):
    gates = prefix[:]
    wires = kept[:]
    for op, a, b in suffix:
        gates.append((op, wires[a], wires[b]))
        wires.append(INPUTS + len(gates) - 1)
    out = direct if direct is not None else wires[-1]
    for old in ends:
        gates.append(('or', old, out))
        out = INPUTS + len(gates) - 1
    assert len(gates) <= TARGET
    for index, row in enumerate(tests):
        values = [(row >> i) & 1 for i in range(INPUTS)]
        for op, a, b in gates:
            values.append(apply_gate(op, values[a], values[b]))
        assert values[out] == (index < 24), (index, row, values[out])
    return {'gates': gates, 'output': out}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixed', type=int, choices=(3, 4, 5), default=4)
    parser.add_argument('--shape', type=int, choices=range(3), default=0)
    parser.add_argument('--seconds', type=int, default=8)
    parser.add_argument('--limit', type=int)
    parser.add_argument('--live', action='store_true')
    parser.add_argument('--only-cap', action='store_true')
    args = parser.parse_args()
    data = (ROOT / '.pnp-local/tmp/L18878_tests.txt').read_text().split()
    tests = list(map(int, data))
    assert len(tests) == 177
    stars = [[next(j for j in range(6, INPUTS) if row >> j & 1)
              for row in tests[:24] if row >> i & 1] for i in range(6)]
    assert all(len(star) == 4 for star in stars)
    options = []
    for fixed in combinations(range(6), args.fixed):
        prefix, ends = prefix_gates(fixed, stars, args.shape)
        positive = [row for row in tests[:24] if all(not (row >> i & 1) for i in fixed)]
        kept, yes, no = projected_inputs(prefix, positive, tests[24:])
        options.append((len(kept) * len(no), fixed, prefix, ends, kept, yes, no))
    for _, fixed, prefix, ends, kept, yes, no in sorted(options)[:args.limit]:
        stem = f'p{args.fixed}-s{args.shape}-' + ''.join(map(str, fixed))
        cap = TARGET - len(prefix) - len(ends)
        print(stem, 'inputs', len(kept), 'tests', len(yes), len(no), 'cap', cap, flush=True)
        forced = sum(bool(m) and m & (m - 1) == 0 for m in separating_pairs(yes, no))
        sizes = range(max(1, forced - 1), cap + 1) if args.live and not args.only_cap else (cap,)
        for size in sizes:
            status, suffix, direct = synthesise(
                kept, yes, no, size, STAGE / (f'{stem}-{size}.cnf'), args.seconds, args.live)
            print(stem, 'size', size, status, flush=True)
            if status == 'SAT':
                result = complete(prefix, ends, kept, suffix, direct, tests)
                (STAGE / 'witness.json').write_text(json.dumps(result, indent=2) + '\n')
                print('Verified witness', len(result['gates']), flush=True)
                return


if __name__ == '__main__':
    main()
