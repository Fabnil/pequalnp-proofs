"""Search for a circuit for threshold two at the gate-elimination bound."""

from __future__ import annotations

import argparse
from functools import reduce
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from circuit_search import problem


N = 8
GATES = 18
ROOT = Path(__file__).resolve().parents[1]


def encode(seconds: int, n: int, gates: int, *, pair_projection: bool) -> str:
    cases = [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    width = len(cases)
    full = (1 << width) - 1
    wires = [sum(1 << j for j, case in enumerate(cases) if case & (1 << i)) for i in range(n)]
    target = full ^ ((1 << n) - 1)
    smt, _ = problem(wires, target, width, gates, allow_not=False, timeout=seconds, required=set(range(n)))
    indices = (n + 1 + gates).bit_length()

    def numeral(value: int, bits: int) -> str:
        return f"(_ bv{value} {bits})"

    def slot(value: int) -> str:
        return numeral(value, indices)

    def reads(gate: int, source: int) -> str:
        return f"(or (= a{gate} {slot(source)}) (= b{gate} {slot(source)}))"

    def count(predicates: list[str]) -> str:
        summands = [f"(ite {p} (_ bv1 5) (_ bv0 5))" for p in predicates]
        return reduce(lambda a, b: f"(bvadd {a} {b})", summands, "(_ bv0 5)")

    # Fix the first gate up to input permutation. The remaining topological
    # ordering rule can start at the second gate.
    lines = [line for line in smt.splitlines() if not line.startswith("(assert (=> (and (not skip1) ")]
    additions = [f"(assert (not skip{gates - 1}))", f"(assert (= a0 {slot(0)}))", f"(assert (= b0 {slot(1)}))"]
    for i in range(n):
        additions.append(f"(assert (= {count([reads(g, i) for g in range(gates)])} (_ bv2 5)))")
    for gate in range(gates):
        additions.extend([
            f"(assert (not {reads(gate, n)}))",
            f"(assert (=> (or (bvult a{gate} {slot(n)}) (bvult b{gate} {slot(n)})) or{gate}))",
        ])
        if gate < gates - 1:
            consumers = [reads(j, n + 1 + gate) for j in range(gate + 1, gates)]
            fanout = count(consumers)
            additions.append(f"(assert (bvule {fanout} (_ bv2 5)))")
            if pair_projection:
                # A gate that reads two raw inputs cannot be shared. Zeroing both
                # removes it, its two consumers, and the other reader of each raw input.
                additions.append(f"(assert (=> (bvult b{gate} {slot(n)}) (bvule {fanout} (_ bv1 5))))")

    # Setting one input to zero already removes its two readers. The other
    # gates must be distinct on the surviving singleton and pair inputs,
    # because saving a third gate contradicts the checked lower bound
    # for the threshold at two on one fewer input.
    sources = [numeral(t, width) for t in (*wires, 0)]
    for gate in range(gates):
        active = f"out{gate}"
        for i, truth in enumerate(wires):
            keep = numeral(full ^ truth, width)
            projection = f"(bvand {active} {keep})"
            distinct = " ".join(f"(not (= {projection} (bvand {prior} {keep})))" for prior in sources)
            additions.append(f"(assert (=> (not {reads(gate, i)}) (and {distinct})))")
        sources.append(active)

    end = lines.index("(check-sat)")
    lines[end:end] = additions
    return "\n".join(lines)


def read_model(raw: str, n: int, gates: int) -> list[tuple[str, int, int]]:
    values = dict(re.findall(r"\((\w+) (#x[0-9a-fA-F]+|#b[01]+|true|false)\)", raw))

    def get(key: str) -> int:
        bitvec = values[key]
        wire = int(bitvec[2:], 16 if bitvec.startswith("#x") else 2)
        if wire == n:
            raise ValueError("Unexpected reference to the dummy wire")
        return wire - (wire > n)

    return [("or" if values[f"or{k}"] == "true" else "and", get(f"a{k}"), get(f"b{k}"))
            for k in range(gates)]


def verify(gates: list[tuple[str, int, int]], n: int) -> None:
    for x in range(1 << n):
        bank = [bool(x & (1 << i)) for i in range(n)]
        for op, a, b in gates:
            bank.append(bank[a] or bank[b] if op == "or" else bank[a] and bank[b])
        if bank[-1] != bool(x & (x - 1)):
            raise ValueError(f"Wrong answer on input {x}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=int, default=48, choices=range(1, 121))
    parser.add_argument("--inputs", type=int, default=N, choices=(8, 10))
    args = parser.parse_args()
    n = args.inputs
    gates = GATES if n == 8 else 23
    stem = f"crown{gates}"
    smt = encode(args.timeout, n, gates, pair_projection=(n == 10))
    run = ROOT / ".pnp-local/runs"
    (run / f"{stem}.smt2").write_text(smt, encoding="utf-8")
    result = subprocess.run(["/opt/homebrew/bin/z3", "-in", "-memory:650"], input=smt, text=True,
                            capture_output=True, timeout=args.timeout + 10)
    (run / f"{stem}.smt.log").write_text(result.stdout + result.stderr, encoding="utf-8")
    status = result.stdout.partition("\n")[0]
    print(status or result.stderr[:500], flush=True)
    if status == "sat":
        witness = read_model(result.stdout, n, gates)
        verify(witness, n)
        (run / f"{stem}.witness.json").write_text(json.dumps(witness, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
