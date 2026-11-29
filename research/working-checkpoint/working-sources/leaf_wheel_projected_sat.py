"""Search with the proven incomparability of the double-leaf cofactor's operands."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess

import leaf_wheel_core_sat as base


base.INPUTS = 8
base.GATES = 13
LEAVES = (2, 3)
NEIGHBORS = (5, 6)
EDGES = [(0, 4), (1, 4), (0, 5), (2, 5), (1, 6), (3, 6), (5, 6),
         (0, 7), (1, 7), (4, 7), (5, 7), (6, 7)]
EDGE_ROWS = [1 << i | 1 << j for i, j in EDGES]
ROWS = range(1 << base.INPUTS)
TRUE_ROWS = {row for row in ROWS if any((row & e) == e for e in EDGE_ROWS)}


class Projected(base.Model):
    def __init__(self):
        super().__init__()
        self.reads_leaf = [[self.cnf.variable() for _ in LEAVES] for _ in self.operators]
        self.or_path = [[self.cnf.variable() for _ in LEAVES] for _ in self.operators]
        self.inputs = []

    def choose_topology(self):
        c = self.cnf
        c.one([ops[2] for ops in self.operators[:-1]])
        c.add(-self.operators[-1][2])
        for subset in combinations(range(base.GATES), base.GATES - 3):
            c.add(*(self.operators[i][0] for i in subset))
        for k, leaf in enumerate(LEAVES):
            c.one([flags[k] for flags in self.reads_leaf])
        for g, (ops, left, right) in enumerate(zip(self.operators, self.left, self.right)):
            c.one(ops)
            c.one(left)
            c.one(right)
            is_and, is_or, is_not = ops
            flags = self.reads_leaf[g]
            c.add(-flags[0], -flags[1])
            for k, leaf in enumerate(LEAVES):
                flag = flags[k]
                c.add(-flag, is_or)
                c.add(-flag, left[leaf], right[leaf])
                c.add(-left[leaf], flag)
                c.add(-right[leaf], flag)
                c.add(-flag, self.or_path[g][k])
                c.add(-self.or_path[g][k], -flags[1 - k])
                for past in range(g):
                    for port in (left, right):
                        c.add(-is_or, -port[base.INPUTS + past], -self.or_path[past][k], self.or_path[g][k])
            # The graph symmetry exchanges the two leaves.
            c.add(-flags[1], *(self.reads_leaf[past][0] for past in range(g)))
            for i, a in enumerate(left):
                c.add(-is_not, -a, right[i])
                for b in right[:i + 1]:
                    c.add(is_not, -a, -b)
            if g:
                prior = base.INPUTS + g - 1
                for first in range(3):
                    for second in range(first):
                        c.add(left[prior], right[prior], -self.operators[g - 1][first], -ops[second])
        for w in range(base.INPUTS + base.GATES - 1):
            start = max(0, w - base.INPUTS + 1)
            c.add(*(port[g][w] for g in range(start, base.GATES) for port in (self.left, self.right)))

    def run_row(self, row):
        c = self.cnf
        wires = []
        ports = []
        for ops, left, right in zip(self.operators, self.left, self.right):
            a, b, out = c.variable(), c.variable(), c.variable()
            self.constrain_read(left, a, wires, row)
            self.constrain_read(right, b, wires, row)
            is_and, is_or, is_not = ops
            c.add(-is_and, -out, a)
            c.add(-is_and, -out, b)
            c.add(-is_and, out, -a, -b)
            c.add(-is_or, out, -a)
            c.add(-is_or, out, -b)
            c.add(-is_or, -out, a, b)
            c.add(-is_not, -out, -a)
            c.add(-is_not, out, a)
            for leaf, neighbor in zip(LEAVES, NEIGHBORS):
                if row not in TRUE_ROWS and row & (1 << neighbor):
                    c.add(-left[leaf], -b)
                    c.add(-right[leaf], -a)
            ports.append((a, b))
            wires.append(out)
        self.inputs.append(ports)
        c.add(wires[-1] if row in TRUE_ROWS else -wires[-1])

    def require_incomparability(self, rows, g, guard):
        for swap in (False, True):
            witnesses = []
            for row in rows:
                a, b = self.inputs[row][g]
                if swap:
                    a, b = b, a
                w = self.cnf.variable()
                self.cnf.add(-w, a)
                self.cnf.add(-w, -b)
                witnesses.append(w)
            self.cnf.add(*guard, *witnesses)

    def build(self):
        self.choose_topology()
        for row in ROWS:
            self.run_row(row)
        both_off = [r for r in ROWS if all(not r & (1 << i) for i in LEAVES)]
        one_off = [[r for r in ROWS if not r & (1 << i)] for i in LEAVES]
        for g, (flags, ops) in enumerate(zip(self.reads_leaf, self.operators)):
            self.require_incomparability(both_off, g, [ops[2], *flags])
            self.require_incomparability(one_off[0], g, [-flags[1]])
            self.require_incomparability(one_off[1], g, [-flags[0]])
        return self.cnf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds', type=int, default=170)
    parser.add_argument('--prefix', type=Path, required=True)
    args = parser.parse_args()
    model = Projected()
    formula = model.build()
    cnf = args.prefix.with_suffix('.cnf')
    formula.write(cnf)
    print(f'{formula.nvars} variables; {len(formula.clauses)} clauses', flush=True)
    solver = Path(__file__).parents[1] / 'lean-4.36.0-darwin_aarch64' / 'bin' / 'cadical'
    run = subprocess.run(['/usr/bin/nice', '-n', '10', str(solver), '-q', '-t', str(args.seconds), str(cnf)],
                         capture_output=True, text=True, timeout=args.seconds + 10)
    args.prefix.with_suffix('.out').write_text(run.stdout + run.stderr)
    print(next((s for s in run.stdout.splitlines() if s.startswith('s ')), 'No verdict'), flush=True)
    if run.returncode == 10:
        lits = {int(i) for line in run.stdout.splitlines() if line.startswith('v ') for i in line[2:].split()}
        circuit = model.witness(lits)
        assert all(base.evaluate(circuit, row) == (row in TRUE_ROWS) for row in ROWS)
        args.prefix.with_suffix('.json').write_text(json.dumps(circuit) + '\n')
        print('Verified all 256 inputs', flush=True)


if __name__ == '__main__':
    main()
