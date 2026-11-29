"""Check the necessary 12-gate, one-NOT cofactor of L-meta-29220."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess


INPUTS = 7
GATES = 12
LEAF = 2
NEIGHBOR = 5
OPERATORS = ('and', 'or', 'not')
EDGES = [(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (3, 5),
         (0, 6), (1, 6), (3, 6), (4, 6), (5, 6)]
EDGE_ROWS = [(1 << a) | (1 << b) for a, b in EDGES]
ROWS = range(1 << INPUTS)
TRUE_ROWS = {row for row in ROWS if any((row & edge) == edge for edge in EDGE_ROWS)}
MAX_NEGATIVE = [row for row in ROWS if row not in TRUE_ROWS and all(
    (row | (1 << i)) in TRUE_ROWS for i in range(INPUTS) if not row & (1 << i))]


class CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[tuple[int, ...]] = []

    def variable(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *literals: int) -> None:
        self.clauses.append(literals)

    def one(self, variables: list[int]) -> None:
        self.add(*variables)
        for a, b in combinations(variables, 2):
            self.add(-a, -b)

    def write(self, path: Path) -> None:
        with path.open('w') as file:
            file.write(f'p cnf {self.nvars} {len(self.clauses)}\n')
            for row in self.clauses:
                file.write(' '.join(map(str, row)) + ' 0\n')


class Model:
    def __init__(self) -> None:
        self.cnf = CNF()
        self.operators = [[self.cnf.variable() for _ in OPERATORS] for _ in range(GATES)]
        self.left = [[self.cnf.variable() for _ in range(INPUTS + g)] for g in range(GATES)]
        self.right = [[self.cnf.variable() for _ in range(INPUTS + g)] for g in range(GATES)]

    def choose_topology(self) -> None:
        choose = self.cnf
        choose.one([p[2] for p in self.operators[:-1]])
        choose.add(-self.operators[-1][2])
        # Any nine gates include an AND if the twelve gates have at least four ANDs.
        for subset in combinations(range(GATES), 9):
            choose.add(*(self.operators[i][0] for i in subset))
        choose.one([port[g][LEAF] for g in range(GATES) for port in (self.left, self.right)])
        for g, (ops, left, right) in enumerate(zip(self.operators, self.left, self.right)):
            choose.one(ops)
            choose.one(left)
            choose.one(right)
            choose.add(-left[LEAF], ops[1])
            choose.add(-right[LEAF], ops[1])
            for i, a in enumerate(left):
                # The second selector is immaterial for a NOT. Set it to the first.
                choose.add(-ops[2], -a, right[i])
                for b in right[:i + 1]:
                    choose.add(ops[2], -a, -b)
            if g:
                previous_output = INPUTS + g - 1
                depend = (left[previous_output], right[previous_output])
                for first in range(3):
                    for second in range(first):
                        # Adjacent independent gates may be placed in operator order.
                        choose.add(*depend, -self.operators[g - 1][first], -ops[second])
        for wire in range(INPUTS + GATES - 1):
            first_consumer = max(0, wire - INPUTS + 1)
            choose.add(*(port[g][wire] for g in range(first_consumer, GATES)
                         for port in (self.left, self.right)))

    def constrain_read(self, selector: list[int], value: int, outputs: list[int], row: int) -> None:
        for i, chosen in enumerate(selector):
            if i < INPUTS:
                self.cnf.add(-chosen, value if row & (1 << i) else -value)
            else:
                source = outputs[i - INPUTS]
                self.cnf.add(-chosen, -value, source)
                self.cnf.add(-chosen, value, -source)

    def run_row(self, row: int, force_not: bool | None = None) -> int:
        choose = self.cnf
        outputs: list[int] = []
        for g, (ops, left, right) in enumerate(zip(self.operators, self.left, self.right)):
            a, b, out = choose.variable(), choose.variable(), choose.variable()
            self.constrain_read(left, a, outputs, row)
            self.constrain_read(right, b, outputs, row)
            is_and, is_or, is_not = ops
            choose.add(-is_and, -out, a)
            choose.add(-is_and, -out, b)
            choose.add(-is_and, out, -a, -b)
            choose.add(-is_or, out, -a)
            choose.add(-is_or, out, -b)
            choose.add(-is_or, -out, a, b)
            if force_not is None:
                choose.add(-is_not, -out, -a)
                choose.add(-is_not, out, a)
                if row not in TRUE_ROWS and row & (1 << NEIGHBOR):
                    choose.add(-left[LEAF], -b)
                    choose.add(-right[LEAF], -a)
            else:
                choose.add(-is_not, out if force_not else -out)
            outputs.append(out)
        return outputs[-1]

    def build(self) -> CNF:
        self.choose_topology()
        for row in ROWS:
            out = self.run_row(row)
            self.cnf.add(out if row in TRUE_ROWS else -out)
        # Removing the NOT would contradict the accepted lower bound of twelve.
        self.cnf.add(*(-self.run_row(edge, False) for edge in EDGE_ROWS))
        self.cnf.add(*(self.run_row(row, True) for row in MAX_NEGATIVE))
        return self.cnf

    def witness(self, values: set[int]) -> list[tuple[str, int, int]]:
        return [(OPERATORS[next(i for i, v in enumerate(ops) if v in values)],
                 next(i for i, v in enumerate(left) if v in values),
                 next(i for i, v in enumerate(right) if v in values))
                for ops, left, right in zip(self.operators, self.left, self.right)]


def evaluate(gates: list[tuple[str, int, int]], row: int) -> bool:
    values = [bool(row & (1 << v)) for v in range(INPUTS)]
    for op, a, b in gates:
        if op == 'not':
            values.append(not values[a])
        elif op == 'and':
            values.append(values[a] and values[b])
        else:
            values.append(values[a] or values[b])
    return values[-1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds', type=int, default=150)
    parser.add_argument('--prefix', required=True, type=Path)
    args = parser.parse_args()
    model = Model()
    cnf = model.build()
    formula = args.prefix.with_suffix('.cnf')
    cnf.write(formula)
    print(f'{cnf.nvars} variables; {len(cnf.clauses)} clauses', flush=True)
    solver = Path(__file__).parents[1] / 'lean-4.36.0-darwin_aarch64' / 'bin' / 'cadical'
    result = subprocess.run(['/usr/bin/nice', '-n', '10', str(solver), '-q', '-t', str(args.seconds), str(formula)],
                            capture_output=True, text=True, timeout=args.seconds + 10)
    args.prefix.with_suffix('.out').write_text(result.stdout + result.stderr)
    print(next((x for x in result.stdout.splitlines() if x.startswith('s ')), 'No verdict'), flush=True)
    if result.returncode == 10:
        literals = {int(i) for line in result.stdout.splitlines() if line.startswith('v ') for i in line[2:].split()}
        gates = model.witness(literals)
        assert all(evaluate(gates, row) == (row in TRUE_ROWS) for row in ROWS)
        args.prefix.with_suffix('.json').write_text(json.dumps(gates) + '\n')
        print('Verified all 128 assignments', flush=True)


if __name__ == '__main__':
    main()
