"""Search the K={0,...,4} two-tap monotone repair for L-meta-4242."""

import argparse
import itertools
import json
from pathlib import Path
import subprocess


SCRATCH = Path(__file__).resolve().parent
SOLVER = SCRATCH.parents[2] / 'lean-4.36.0-darwin_aarch64' / 'bin' / 'cadical'
POINTS = range(5)
OFFSETS = (0, 1, 3, 9)
NEIGHBORS = [{(p - d) % 13 for d in OFFSETS} for p in range(13)]
LINES = sorted(set.union(*(NEIGHBORS[p] for p in POINTS)))
RAW = list(POINTS) + [13 + l for l in LINES]


def tests():
    positive = [(1 << p) | (1 << (13 + l)) for p in range(13) for l in NEIGHBORS[p]]
    negative = []
    for mask in range(1 << 13):
        points = {p for p in range(13) if mask >> p & 1}
        lines = set(range(13)).difference(*(NEIGHBORS[p] for p in points))
        if any(not (NEIGHBORS[p] & lines) for p in range(13) if p not in points):
            continue
        if len(points) <= 2 or len(lines) <= 2 or (
            len(points) == 3 and set.intersection(*(NEIGHBORS[p] for p in points))
        ):
            negative.append(mask | sum(1 << (13 + l) for l in lines))
    assert len(positive) == 52 and len(negative) == 236
    return positive, negative


def project(row):
    return sum((row >> j & 1) << i for i, j in enumerate(RAW))


def report_gaps(positive, negative):
    downset = set()
    for mask in negative:
        row = mask
        while row:
            downset.add(row)
            row = (row - 1) & mask
    downset.add(0)
    missing = [row for row in range(1 << len(RAW)) if row not in downset
               and not any(row & edge == edge for edge in positive)]
    assert len(missing) == 8
    for row in missing:
        support = [i for i in range(len(RAW)) if row >> i & 1]
        assert all((row ^ (1 << i)) in downset for i in support)
        point_set = [RAW[i] for i in support if RAW[i] < 13]
        line_set = [RAW[i] - 13 for i in support if RAW[i] >= 13]
        assert len(point_set) == len(line_set) == 3
        print(point_set, line_set)


class Formula:
    def __init__(self):
        self.var_count = 0
        self.clauses = []

    def var(self):
        self.var_count += 1
        return self.var_count

    def clause(self, *variables):
        self.clauses.append(variables)

    def choose(self, count):
        indices = [self.var() for _ in range(count)]
        self.clause(*indices)
        for a, b in itertools.combinations(indices, 2):
            self.clause(-a, -b)
        return indices

    def write(self, path):
        with path.open('w') as handle:
            handle.write(f'p cnf {self.var_count} {len(self.clauses)}\n')
            for clause in self.clauses:
                handle.write(' '.join(map(str, (*clause, 0))) + '\n')


def build(rows, positives, budget, fix_twin):
    f = Formula()
    readers = [[] for _ in range(len(RAW) + budget)]
    tap_a = f.choose(budget)
    gates = []
    signals = [[bool(row >> j & 1) for row in rows] for j in range(len(RAW))]
    for i in range(budget):
        n = len(signals)
        left, right = f.choose(n), f.choose(n)
        either, copy = f.var(), f.var()
        output = [f.var() for _ in rows]
        f.clause(-copy, either)
        for j in range(n):
            f.clause(-left[j], -right[j], copy)
            f.clause(-copy, -left[j], right[j])
            for k in range(j):
                f.clause(-left[j], -right[k])
        if i == 0 and fix_twin:
            f.clause(left[RAW.index(13 + 5)])
            f.clause(right[RAW.index(13 + 11)])
            f.clause(either)
        arms = []
        for choices in (left, right):
            arm = [f.var() for _ in rows]
            arms.append(arm)
            for choose, source, reads in zip(choices, signals, readers):
                reads.append(choose)
                for x, y in zip(source, arm):
                    if isinstance(x, bool):
                        f.clause(-choose, y if x else -y)
                    else:
                        f.clause(-choose, -x, y)
                        f.clause(-choose, x, -y)
            # Useful ORs grow positive support and useful ANDs shrink negative support.
            for lower, upper, disable, sign in (
                (0, positives, -either, 1), (positives, len(rows), either, -1)
            ):
                changes = [f.var() for _ in range(lower, upper)]
                f.clause(disable, copy, *changes)
                for k, changed in enumerate(changes, lower):
                    f.clause(-changed, output[k] * sign)
                    f.clause(-changed, -arm[k] * sign)
        for a, b, z in zip(*arms, output):
            f.clause(either, -z, a)
            f.clause(either, -z, b)
            f.clause(either, z, -a, -b)
            f.clause(-either, -a, z)
            f.clause(-either, -b, z)
            f.clause(-either, a, b, -z)
        f.clause(*output[:positives])
        readers[n].append(tap_a[i])
        gates.append((left, right, either))
        signals.append(output)
    for reads in readers[:-1]:
        f.clause(*reads)
    for k, b in enumerate(signals[-1]):
        if k < positives:
            f.clause(b)
        for select, signal in zip(tap_a, signals[len(RAW):]):
            if k < positives:
                f.clause(-select, signal[k])
            else:
                f.clause(-select, -b, -signal[k])
    return f, gates, tap_a


def check(positive, negative, gates, first):
    full = []
    index = list(RAW)

    def add(op, a, b):
        full.append((op, a, b))
        return 26 + len(full) - 1

    for op, a, b in gates:
        index.append(add(op, index[a], index[b]))
    a, b = index[first], index[-1]
    other_stars = []
    for p in range(5, 13):
        line, *rest = sorted(13 + l for l in NEIGHBORS[p])
        for other in rest:
            line = add('or', line, other)
        other_stars.append(add('and', p, line))
    h, *rest = other_stars
    for star in rest:
        h = add('or', h, star)
    outputs = [add('or', h, a), add('or', h, b)]

    def both(row):
        wires = [bool(row >> i & 1) for i in range(26)]
        for op, l, r in full:
            wires.append((wires[l] or wires[r]) if op == 'or' else (wires[l] and wires[r]))
        return all(wires[o] for o in outputs)

    assert all(both(r) for r in positive)
    assert not any(both(r) for r in negative)
    assert len(full) <= 62
    return {'gates': full, 'two_outputs': outputs, 'positive_rows': 52, 'negative_rows': 236}


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--seconds', type=int, default=37)
    args.add_argument('--fix-twin', action='store_true')
    args.add_argument('--analyze-only', action='store_true')
    options = args.parse_args()
    positive, negative = tests()
    p = sorted({project(row) for row in positive if row & 31})
    unique = sorted({project(row) for row in negative})
    maximal = [row for row in unique if not any(row != s and row & s == row for s in unique)]
    assert len(p) == 20 and len(unique) == 211 and len(maximal) == 44
    if options.analyze_only:
        report_gaps(p, maximal)
        return
    f, gates, a = build(p + maximal, len(p), 21, options.fix_twin)
    cnf = SCRATCH / 'five-stars.cnf'
    f.write(cnf)
    print(f'{len(RAW)} inputs, {len(p)}+{len(maximal)} rows, {f.var_count} variables, '
          f'{len(f.clauses)} clauses', flush=True)
    solver = subprocess.run(
        ['nice', '-n', '15', str(SOLVER), '-t', str(options.seconds), '--seed=4242', str(cnf)],
        timeout=options.seconds + 5, capture_output=True, text=True,
    )
    (SCRATCH / 'five-stars.log').write_text(solver.stdout + solver.stderr)
    status = [line for line in solver.stdout.splitlines()
              if line.startswith('s ') or line == 'c UNKNOWN']
    print(' '.join(status), 'exit', solver.returncode, flush=True)
    if solver.returncode != 10:
        return
    model = {int(x) for l in solver.stdout.splitlines() if l.startswith('v ')
             for x in l.split()[1:] if int(x) > 0}

    def chosen(choices):
        return next(i for i, v in enumerate(choices) if v in model)

    program = [('or' if op in model else 'and', chosen(left), chosen(right))
               for left, right, op in gates]
    witness = check(positive, negative, program, len(RAW) + chosen(a))
    (SCRATCH / 'five-stars.witness.json').write_text(json.dumps(witness, indent=2) + '\n')
    print('Verified all 288 original tests', flush=True)


if __name__ == '__main__':
    main()
