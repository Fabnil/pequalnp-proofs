from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys


TABLE = 14500150567228511850
PAIRING = (2, 3, 5, 6, 1, 0, 4, 7)
GATES27 = (
    ('or', 2, 13), ('or', 4, 9), ('or', 7, 15), ('or', 16, 18),
    ('or', 1, 11), ('or', 5, 8), ('or', 0, 10), ('or', 3, 14),
    ('or', 19, 21), ('or', 22, 24), ('or', 6, 12), ('or', 22, 26),
    ('or', 16, 17), ('or', 20, 28), ('or', 17, 19), ('or', 17, 18),
    ('or', 7, 12), ('or', 6, 15), ('and', 23, 25), ('and', 27, 29),
    ('and', 21, 30), ('and', 20, 31), ('and', 32, 33), ('or', 34, 35),
    ('or', 39, 36), ('or', 40, 37), ('or', 41, 38),
)
ROWS = [(i,) for i in range(8)] + list(combinations(range(8), 2))
WANT = [False] * 8 + [bool(TABLE >> (8 * i + PAIRING[j]) & 1) for i, j in ROWS[8:]]
POSITIVE = [i for i, yes in enumerate(WANT) if yes]
SCRATCH = Path(__file__).parent
SOLVER = Path('.pnp-local/lean-4.36.0-darwin_aarch64/bin/cadical')


def offdiag_seed():
    known = {22: 0, 20: 1, 16: 2, 23: 3, 17: 4, 21: 5, 26: 6, 18: 7}
    active = set()

    def trace(w):
        if w not in known and w not in active:
            active.add(w)
            _, a, b = GATES27[w - 16]
            trace(a)
            trace(b)

    trace(41)
    result = []
    while active:
        options = []
        for w in active:
            op, a, b = GATES27[w - 16]
            if a in known and b in known:
                left, right = sorted((known[a], known[b]))
                options.append((right, left, op, w))
        right, left, op, w = min(options)
        known[w] = 8 + len(result)
        result.append((op, left, right))
        active.remove(w)
    return result


def evaluate(gates, values):
    values = list(values)
    for op, a, b in gates:
        values.append(values[a] or values[b] if op == 'or' else values[a] and values[b])
    return values


def neg(x):
    return not x if isinstance(x, bool) else -x


class CNF:
    def __init__(self):
        self.last = 0
        self.clauses = []

    def var(self):
        self.last += 1
        return self.last

    def require(self, *clause):
        if any(x is True for x in clause):
            return
        self.clauses.append(tuple(x for x in clause if x is not False))

    def exactly_one(self, chooser):
        self.require(*chooser)
        for a, b in combinations(chooser, 2):
            self.require(-a, -b)

    def select(self, choices, inputs, width):
        output = [self.var() for _ in range(width)]
        for i, v in choices.items():
            for x, y in zip(inputs[i], output):
                self.require(-v, neg(x), y)
                self.require(-v, x, -y)
        return output

    def write(self, p):
        with p.open('w') as f:
            print('p cnf', self.last, len(self.clauses), file=f)
            for row in self.clauses:
                print(*row, 0, file=f)


def build(fixed, length):
    width = len(ROWS)
    values = [evaluate(fixed, [i in row for i in range(8)]) for row in ROWS]
    values = [list(w) for w in zip(*values)]
    clauses = CNF()
    gates = []
    start = 8 + len(fixed)
    readers = {i: [] for i in range(start + length - len(fixed))}

    for wire in range(start, 8 + length):
        left = {i: clauses.var() for i in range(wire - 1)}
        right = {i: clauses.var() for i in range(1, wire)}
        either = clauses.var()
        if wire == 7 + length:
            result = WANT
        else:
            result = [clauses.var() for _ in ROWS]
        clauses.exactly_one(left.values())
        clauses.exactly_one(right.values())
        for a, choice_a in left.items():
            for b, choice_b in right.items():
                if a >= b:
                    clauses.require(-choice_a, -choice_b)
        for i, choice in left.items():
            readers[i].append(choice)
        for i, choice in right.items():
            readers[i].append(choice)

        if gates:
            previous_right = gates[-1][1]
            for a, choice_a in previous_right.items():
                for b, choice_b in right.items():
                    if a > b:
                        clauses.require(-choice_a, -choice_b)
        a, b = [clauses.select(c, values, width) for c in (left, right)]
        first_wins, second_wins = [], []
        for x, y, z in zip(a, b, result):
            clauses.require(-either, -x, z)
            clauses.require(-either, -y, z)
            clauses.require(-either, x, y, neg(z))
            clauses.require(either, x, neg(z))
            clauses.require(either, y, neg(z))
            clauses.require(either, -x, -y, z)
            # Both fanins must affect the gate on the care set.
            fw, sw = clauses.var(), clauses.var()
            clauses.require(-fw, x)
            clauses.require(-fw, -y)
            clauses.require(-sw, -x)
            clauses.require(-sw, y)
            first_wins.append(fw)
            second_wins.append(sw)
        clauses.require(*first_wins)
        clauses.require(*second_wins)
        if wire != 7 + length:
            clauses.require(*(result[i] for i in POSITIVE))
            clauses.require(*(neg(v) if expected else v for v, expected in zip(result, WANT)))
            for pair_index, (i, j) in enumerate(ROWS[8:], 8):
                clauses.require(-result[i], result[pair_index])
                clauses.require(-result[j], result[pair_index])
        gates.append((left, right, either))
        values.append(result)

    for wire in range(7 + length):
        if wire >= start or wire < 8 and all(wire not in g[1:] for g in fixed):
            clauses.require(*readers[wire])
    return clauses, gates


def run(length, prefix, seconds):
    fixed = offdiag_seed()[:prefix]
    clauses, gates = build(fixed, length)
    p = SCRATCH / f'suffix-{length}-{prefix}.cnf'
    clauses.write(p)
    solver = subprocess.run(
        ['nice', '-n', '15', str(SOLVER), '-t', str(seconds), str(p)],
        capture_output=True, text=True, timeout=seconds + 5,
    )
    status = next((line for line in solver.stdout.splitlines() if line.startswith('s ')), 'no status')
    print(length, 'gates, fixed prefix', prefix, clauses.last, len(clauses.clauses), status, flush=True)
    if solver.returncode != 10:
        return False
    selected = {int(v) for line in solver.stdout.splitlines() if line.startswith('v ')
                for v in re.findall(r'(?<!\S)[1-9][0-9]*(?!\S)', line)}
    code = list(fixed)
    for a, b, either in gates:
        left = next(i for i, v in a.items() if v in selected)
        right = next(i for i, v in b.items() if v in selected)
        code.append(('or' if either in selected else 'and', left, right))
    assert all(evaluate(code, [i in row for i in range(8)])[-1] == actual for row, actual in zip(ROWS, WANT))
    (SCRATCH / 'witness-z.txt').write_text(''.join(f'{o} {a} {b}\n' for o, a, b in code))
    print('witness', code, flush=True)
    return True


if __name__ == '__main__':
    # Collapsing the published 15-gate solution into the SAT representation checks the encoding.
    assert all(evaluate(offdiag_seed(), [i in row for i in range(8)])[-1] == actual for row, actual in zip(ROWS, WANT))
    for case in sys.argv[1:]:
        length, prefix, limit = map(int, case.split(':'))
        if run(length, prefix, limit):
            break
