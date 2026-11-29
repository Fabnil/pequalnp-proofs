"""Search for a circuit for the exact graph on L-meta-9822."""

import argparse
from itertools import combinations
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]
STAGE = Path(__file__).parent
SOLVER = ROOT / ".pnp-local/lean-4.36.0-darwin_aarch64/bin/cadical"
WIDTH = 8
SIZE = 15
EDGES = [(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6),(0,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
RULES = [(1 << u) | (1 << v) for u, v in EDGES]
TARGET = [any(row & mask == mask for mask in RULES) for row in range(1 << WIDTH)]


class CircuitEncoding:
    def __init__(self, rows, monotone, prefix):
        self.prefix = prefix
        self.variable = 0
        self.clauses = []
        self.rows = rows
        self.monotone = monotone
        self.sources = []
        self.connectives = []
        self.values = []
        for gate in range(SIZE):
            self.gate(gate)
        for row, val in zip(rows, self.values[-1]):
            self.clauses.append([val if TARGET[row] else -val])
        # Number gates greedily by increasing largest parent.
        for (_, prior), (_, after) in zip(self.sources[:prefix-1], self.sources[1:prefix]):
            self.clauses.extend([-prior[a], -after[b]] for a in range(len(prior)) for b in range(a))
        for w in range(WIDTH + SIZE - 1):
            uses = [side[w] for gate in self.sources for side in gate if w < len(side)]
            self.clauses.append(uses)

    def variables(self, count):
        out = list(range(1 + self.variable, 1 + self.variable + count))
        self.variable += count
        return out

    def exactly_one(self, options):
        self.clauses.append(options)
        self.clauses.extend([-a, -b] for a, b in combinations(options, 2))

    def gate(self, gate):
        width = WIDTH + gate
        left, right = (self.variables(width) for _ in range(2))
        for choices in (left, right):
            self.exactly_one(choices)
        self.clauses.extend([-left[a], -right[b]] for a in range(width) for b in range(a))
        ops = self.variables(2 if self.monotone else 3)
        self.exactly_one(ops)
        if gate < self.prefix:
            self.clauses.append([ops[1]])
        if not self.monotone:
            self.clauses.extend([-ops[2], -l, r] for l, r in zip(left, right))
        lbits, rbits, result = (self.variables(len(self.rows)) for _ in range(3))
        for side, bits in ((left, lbits), (right, rbits)):
            for wire, choose in enumerate(side):
                for ri, (row, bit) in enumerate(zip(self.rows, bits)):
                    if wire < WIDTH:
                        self.clauses.append([-choose, bit if row & (1 << wire) else -bit])
                    else:
                        previous = self.values[wire - WIDTH][ri]
                        self.clauses.extend(([-choose, bit, -previous], [-choose, -bit, previous]))
        for l, r, out in zip(lbits, rbits, result):
            self.clauses.extend(([-ops[0], -out, l], [-ops[0], -out, r], [-ops[0], out, -l, -r],
                                 [-ops[1], out, -l], [-ops[1], out, -r], [-ops[1], -out, l, r]))
            if not self.monotone:
                self.clauses.extend(([-ops[2], out, l], [-ops[2], -out, -l]))
        self.sources.append((left, right))
        self.connectives.append(ops)
        self.values.append(result)

    def write(self, path):
        with path.open("w") as file:
            file.write(f"p cnf {self.variable} {len(self.clauses)}\n")
            for clause in self.clauses:
                file.write(" ".join(map(str, clause)) + " 0\n")

    def read_witness(self, output):
        true_vars = {int(s) for line in output.splitlines() if line.startswith("v ")
                     for s in line.split()[1:] if int(s) > 0}
        for (left, right), ops in zip(self.sources, self.connectives):
            select = lambda options: next(index for index, literal in enumerate(options)
                                          if literal in true_vars)
            yield select(ops), select(left), select(right)


def incorrect_rows(witness):
    for row, target in enumerate(TARGET):
        vals = [bool(row & (1 << i)) for i in range(WIDTH)]
        for op, l, r in witness:
            a, b = vals[l], vals[r]
            vals.append((a and b) if op == 0 else ((a or b) if op == 1 else (not a)))
        if vals[-1] != target:
            yield row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("mono", "signed"))
    parser.add_argument("--seconds", type=int, default=150)
    parser.add_argument("--prefix", type=int, required=True)
    args = parser.parse_args()
    monotone = args.mode == "mono"
    negatives = [r for r, f in enumerate(TARGET) if not f and all(
        TARGET[r | (1 << v)] for v in range(WIDTH) if not r & (1 << v))]
    rows = set([*RULES, *negatives])
    if not monotone:
        rows.update(r for r in range(1 << WIDTH) if bin(r).count('1') <= 2)
    cnf = STAGE / f"witness_prefix{args.prefix}_{args.mode}.cnf"
    for attempt in range(6):
        enc = CircuitEncoding(sorted(rows), monotone, args.prefix)
        enc.write(cnf)
        print(args.mode, "round", attempt, "rows", len(rows), "clauses", len(enc.clauses), flush=True)
        result = subprocess.run([str(SOLVER), "-t", str(args.seconds), str(cnf)],
                                capture_output=True, text=True, timeout=args.seconds + 10)
        print("status", result.returncode, flush=True)
        (STAGE / f"witness_prefix{args.prefix}_{args.mode}.solver.log").write_text(result.stdout + result.stderr)
        if result.returncode != 10:
            return
        witness = list(enc.read_witness(result.stdout))
        bad = list(incorrect_rows(witness))
        if not bad:
            (STAGE / f"witness_prefix{args.prefix}_{args.mode}.result").write_text(repr(witness) + "\n")
            print("Found a circuit verified on the full table", flush=True)
            return
        print("Counterexample rows", len(bad), flush=True)
        rows.update(sorted(bad, key=lambda r: bin(r).count('1'))[:24])


if __name__ == "__main__":
    main()
