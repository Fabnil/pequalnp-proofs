"""Search bounded RUP traces by adding counterexample partial assignments."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import random
import re
import subprocess
import time

from rup_search import bits, negated, pigeonhole, propagate, verify


def any_of(parts: list[str]) -> str:
    if not parts:
        return "false"
    return f"(or {' '.join(parts)})"


def all_of(parts: list[str]) -> str:
    if not parts:
        return "true"
    return f"(and {' '.join(parts)})"


class TraceSearch:
    def __init__(self, variables: int, budget: int) -> None:
        self.width = 2 * variables
        self.steps = budget - 1
        self.frames: set[int] = set()
        self.clauses = [[f"c{t}_{i}" for i in range(self.width)] for t in range(self.steps)]
        self.solver = subprocess.Popen(
            ["/opt/homebrew/bin/z3", "-in", "-memory:900"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        headers = ["(set-option :timeout 2600)", "(set-option :print-success false)"]
        headers.extend(f"(declare-fun {lit} () Bool)" for clause in self.clauses for lit in clause)
        self.write(headers)

    def close(self) -> None:
        if self.solver.poll() is None:
            self.solver.terminate()
        self.solver.wait(timeout=5)

    def write(self, lines: list[str]) -> None:
        assert self.solver.stdin is not None
        self.solver.stdin.write("\n".join(lines) + "\n")
        self.solver.stdin.flush()

    def value(self) -> str:
        assert self.solver.stdout is not None
        line = self.solver.stdout.readline()
        while line.lstrip().startswith("(") and line.count("(") > line.count(")"):
            tail = self.solver.stdout.readline()
            if not tail:
                break
            line += tail
        return line.strip()

    def add_frame(self, assigned: int) -> None:
        if assigned in self.frames:
            return
        self.frames.add(assigned)
        frame = len(self.frames)
        universe = (1 << self.width) - 1
        false = negated(assigned)
        unknown = universe ^ (assigned | false)
        defined: list[str] = []
        possible: list[str] = []
        no_dead: list[str] = []
        for i, clause in enumerate(self.clauses):
            sat = any_of([clause[k] for k in bits(assigned)])
            open_lits = [clause[k] for k in bits(unknown)]
            alive = f"live{frame}_{i}"
            defined.append(f"(define-fun {alive} () Bool {any_of([clause[k] for k in bits(universe ^ false)])})")
            if open_lits:
                unit = f"unit{frame}_{i}"
                one = all_of([any_of(open_lits), f"((_ at-most 1) {' '.join(open_lits)})"])
                defined.append(f"(define-fun {unit} () Bool (and (not {sat}) {one}))")
                possible.append(all_of([*no_dead, unit]))
            no_dead.append(alive)
        self.write([*defined, f"(assert {any_of(possible)})"])

    def candidate(self) -> tuple[str, list[int]]:
        self.write(["(check-sat)"])
        status = self.value()
        if status != "sat":
            if status not in {"unsat", "unknown"}:
                raise ValueError(status[:500] or "solver stopped")
            return status, []
        names = " ".join(lit for clause in self.clauses for lit in clause)
        self.write([f"(get-value ({names}))"])
        values = dict(re.findall(r"\((c[0-9]+_[0-9]+) (true|false)\)", self.value()))
        proof = [sum(1 << i for i, lit in enumerate(clause) if values[lit] == "true") for clause in self.clauses]
        return status, proof + [0]


def permute_frame(frame: int, holes: int, rng: random.Random) -> int:
    rows, cols = list(range(holes + 1)), list(range(holes))
    rng.shuffle(rows)
    rng.shuffle(cols)
    result = 0
    for lit in bits(frame):
        row, col = divmod(lit // 2, holes)
        result |= 1 << (2 * (rows[row] * holes + cols[col]) + lit % 2)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("holes", type=int, choices=(3, 4))
    parser.add_argument("budget", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=100)
    parser.add_argument("--copies", type=int, default=6)
    args = parser.parse_args()
    if args.budget < 2 or args.seconds < 1 or args.copies < 0:
        parser.error("expected a budget of at least two, positive time and nonnegative copies")
    base = pigeonhole(args.holes)
    search = TraceSearch(args.holes * (args.holes + 1), args.budget)
    rng = random.Random(8938)
    started = time.monotonic()
    trials = 0
    try:
        search.add_frame(0)
        while time.monotonic() - started < args.seconds:
            status, candidate = search.candidate()
            if status != "sat":
                print(status, f"after {trials} candidates and {len(search.frames)} frames")
                return
            trials += 1
            db = base[:]
            counterexamples = []
            for clause in candidate:
                seed = negated(clause)
                if seed & negated(seed):
                    # A tautological clause contributes no unit propagation information.
                    db.append(clause)
                    continue
                frame, conflict = propagate(db, seed, [])
                if conflict is None:
                    counterexamples.append(frame)
                db.append(clause)
            if not counterexamples:
                valid = [c for c in candidate if not c & negated(c)]
                valid = valid[:valid.index(0) + 1]
                if not verify(args.holes, valid):
                    raise ValueError("Trace matched the constraints but did not verify")
                args.output.write_text(json.dumps(valid) + "\n", encoding="utf-8")
                print(f"Verified {len(valid)} RUP clauses")
                return
            for frame in counterexamples:
                search.add_frame(frame)
                for _ in range(args.copies):
                    search.add_frame(permute_frame(frame, args.holes, rng))
            if trials % 10 == 0:
                print(f"{trials} candidates, {len(search.frames)} frames", flush=True)
        print(f"Time limit after {trials} candidates and {len(search.frames)} frames")
    finally:
        search.close()


if __name__ == "__main__":
    main()
