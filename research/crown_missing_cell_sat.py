"""Exact search for the five-by-five crown with cell (0, 1) removed."""

from __future__ import annotations

import argparse
from itertools import combinations, permutations
from pathlib import Path
import subprocess

from crown_blocks_sat import Cnf
from crown_partial_sat import gate, retained_after_pruning, unequal
from crown_quotient_sat import smaller_table


SIDE = 5
INPUTS = 2 * SIDE
CELLS = tuple((r, SIDE + c) for r in range(SIDE) for c in range(SIDE))
POINTS = (*((v,) for v in range(INPUTS)), *CELLS)
TARGET = (False,) * INPUTS + tuple(r != c - SIDE and (r, c) != (0, SIDE + 1)
                                 for r, c in CELLS)
POSITIVE = [t for t, value in enumerate(TARGET) if value]
NEGATIVE = [t for t, value in enumerate(TARGET) if not value]


def symmetry_representatives() -> set[tuple[int, int]]:
    images = []
    for rest in permutations(range(2, SIDE)):
        order = (0, 1, *rest)
        swap = (1, 0, *rest)
        images.extend((order + tuple(SIDE + v for v in order),
                       tuple(SIDE + v for v in swap) + swap))
    return {pair for pair in combinations(range(INPUTS), 2)
            if pair == min(tuple(sorted((p[pair[0]], p[pair[1]]))) for p in images)}


def encode(size: int):
    cnf = Cnf()
    one = cnf.fresh()
    cnf.clause(one)
    wires = [[one if v in p else -one for p in POINTS] for v in range(INPUTS)]
    topology, reads = [], []
    repeated = [cnf.fresh() for _ in range(INPUTS)]
    first_pairs = symmetry_representatives()
    all_tests = list(range(len(POINTS)))
    neighbors = [{v for t in POSITIVE if u in POINTS[t] for v in POINTS[t] if u != v}
                 for u in range(INPUTS)]
    forbidden = [[t for t in NEGATIVE if neighbors[u].intersection(POINTS[t])]
                 for u in range(INPUTS)]

    # Dropping label 0 or 1 from both sides leaves a full four-by-four crown.
    projections = [[t for t in POSITIVE if u not in POINTS[t] and SIDE + u not in POINTS[t]]
                   for u in (0, 1)]
    signal_present = [[cnf.disjunction(*(w[t] for t in tests)) for w in wires]
                      for tests in projections]
    operand_present: list[list[tuple[int, int]]] = [[] for _ in projections]

    for stage in range(size):
        (left, right, op), (a, b), out = gate(cnf, wires)
        topology.append((left, right, op))
        reads.append([cnf.disjunction(l, r) for l, r in zip(left, right)])
        cnf.clause(*(out[t] for t in POSITIVE))
        for earlier in wires:
            cnf.clause(*unequal(cnf, earlier, out, all_tests, one))

        for u in range(INPUTS):
            for select, other in ((left[u], b), (right[u], a)):
                for v in neighbors[u]:
                    cnf.clause(-select, repeated[u], op, other[v])
                for t in forbidden[u]:
                    cnf.clause(-select, repeated[u], -op, -other[t])

        for idx, tests in enumerate(projections):
            signal_present[idx].append(cnf.disjunction(*(out[t] for t in tests)))
            operand_present[idx].append((cnf.disjunction(*(a[t] for t in tests)),
                                         cnf.disjunction(*(b[t] for t in tests))))
        if stage == 0:
            for u, v in combinations(range(INPUTS), 2):
                if (u, v) not in first_pairs:
                    cnf.clause(-left[u], -right[v])
        elif stage > 1:
            cnf.clause(left[-1], right[-1], smaller_table(cnf, wires[-1], out, -one))
        wires.append(out)

    for u in range(INPUTS + size - 1):
        uses = [stage[u] for stage in reads if u < len(stage)]
        cnf.clause(*uses)
        if u < INPUTS:
            cnf.at_most(uses, 1, escape=repeated[u])

    for present, operands in zip(signal_present, operand_present):
        kept = retained_after_pruning(cnf, INPUTS, reads, present, operands)
        cnf.at_most([-flag for flag in kept], size - 11)
    for bit, expected in zip(wires[-1], TARGET):
        cnf.clause(bit if expected else -bit)
    return cnf, topology


def validate(gates: list[tuple[bool, int, int]]) -> None:
    for point, expected in zip(POINTS, TARGET):
        wires = [v in point for v in range(INPUTS)]
        for op, a, b in gates:
            wires.append(wires[a] or wires[b] if op else wires[a] and wires[b])
        if wires[-1] != expected:
            raise ValueError(f"Wrong circuit value on {point}")


def run(directory: Path, solver: Path, seconds: int, size: int) -> None:
    cnf, topology = encode(size)
    directory.mkdir(parents=True, exist_ok=True)
    instance = directory / f"crown-missing-{size}.cnf"
    cnf.write(instance)
    result = subprocess.run(["/usr/bin/nice", "-n", "8", str(solver), "-q", "-t", str(seconds), str(instance)],
                            text=True, capture_output=True, timeout=seconds + 15)
    if result.returncode == 10 and "s SATISFIABLE" in result.stdout:
        selected = {int(i) for line in result.stdout.splitlines() if line.startswith("v ")
                    for i in line[2:].split() if int(i) > 0}
        gates = [(op in selected, next(i for i, bit in enumerate(a) if bit in selected),
                  next(i for i, bit in enumerate(b) if bit in selected)) for a, b, op in topology]
        validate(gates)
        print("SAT", gates)
    elif result.returncode == 20 and "s UNSATISFIABLE" in result.stdout:
        print("UNSAT", cnf.variables, len(cnf.clauses))
    elif result.returncode == 0 and "UNKNOWN" in result.stdout:
        print("UNKNOWN", cnf.variables, len(cnf.clauses))
    else:
        raise RuntimeError(result.stderr or result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--size", type=int, default=14, choices=range(11, 16))
    args = parser.parse_args()
    run(args.directory, args.solver, args.seconds, args.size)
