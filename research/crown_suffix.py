"""Resynthesize the output after the six row and column ORs of the ten-input witness."""

from __future__ import annotations

from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from circuit_search import problem
from crown18_smt import read_model, verify


ROOT = Path(__file__).resolve().parents[1]
INPUTS = 10
BUDGET = 10
MARGINALS = [12, 14, 16, 18, 20, 22]
OUTPUT_INPUTS = [*MARGINALS, 0, 9]


def or_prefix() -> list[tuple[str, int, int]]:
    source = (ROOT / "research/CrownProduct.lean").read_text(encoding="utf-8")
    witness = source.split("def tenWitness", 1)[1].split("private theorem tenWitnessCorrect", 1)[0]
    gates = re.findall(r"⟨\.(and|or), \[(\d+), (\d+)\]⟩", witness)
    prefix = [(op, int(a), int(b)) for op, a, b in gates[:13]]
    if len(gates) != 24 or any(op != "or" for op, _, _ in prefix):
        raise ValueError("Expected the 24-gate witness with its original OR prefix")
    return prefix


def projected_tests(prefix: list[tuple[str, int, int]]) -> tuple[list[int], int, int]:
    cases = [(i,) for i in range(INPUTS)] + list(combinations(range(INPUTS), 2))
    projected: dict[int, bool] = {}
    for active in cases:
        wires = [i in active for i in range(INPUTS)]
        for _, a, b in prefix:
            wires.append(wires[a] or wires[b])
        encoding = sum(wires[wire] << k for k, wire in enumerate(OUTPUT_INPUTS))
        expected = len(active) == 2
        if encoding in projected and projected[encoding] != expected:
            raise ValueError("The projected promise is inconsistent")
        projected[encoding] = expected
    wires = [sum(((x >> k) & 1) << row for row, x in enumerate(projected))
             for k in range(len(OUTPUT_INPUTS))]
    target = sum(bool(value) << row for row, value in enumerate(projected.values()))
    return wires, target, len(projected)


def encode(wires: list[int], target: int, width: int, seconds: int) -> str:
    sources = len(wires)
    smt, _ = problem(wires, target, width, BUDGET, allow_not=False, timeout=seconds, required=set())
    indices = (sources + 1 + BUDGET).bit_length()
    def slot(i: int) -> str:
        return f"(_ bv{i} {indices})"
    def reads(gate: int, wire: int) -> str:
        return f"(or (= a{gate} {slot(wire)}) (= b{gate} {slot(wire)}))"

    constraints = [f"(assert (not skip{BUDGET - 1}))"]
    for gate in range(BUDGET):
        constraints.append(f"(assert (not {reads(gate, sources)}))")
        for raw in (sources - 2, sources - 1):
            constraints.append(f"(assert (=> {reads(gate, raw)} or{gate}))")
    for raw in (sources - 2, sources - 1):
        terms = " ".join(f"(ite {reads(gate, raw)} (_ bv1 4) (_ bv0 4))"
                         for gate in range(BUDGET))
        constraints.append(f"(assert (= (bvadd {terms}) (_ bv1 4)))")

    return smt.replace("(check-sat)", "\n".join([*constraints, "(check-sat)"]))


def main() -> None:
    prefix = or_prefix()
    wires, target, width = projected_tests(prefix)
    print(f"{width} distinct projected cases", flush=True)
    smt = encode(wires, target, width, seconds=43)
    result = subprocess.run(["/opt/homebrew/bin/z3", "-in", "-memory:600"], input=smt,
                            text=True, capture_output=True, timeout=51)
    run = ROOT / ".pnp-local/runs"
    (run / "crown23.suffix.log").write_text(result.stdout + result.stderr, encoding="utf-8")
    status = result.stdout.partition("\n")[0]
    print(status or result.stderr[:300])
    if status != "sat":
        return
    suffix = read_model(result.stdout, len(wires), BUDGET)
    wires_to_full = [*OUTPUT_INPUTS, *range(INPUTS + len(prefix), INPUTS + len(prefix) + BUDGET)]
    gates = prefix + [(op, wires_to_full[a], wires_to_full[b]) for op, a, b in suffix]
    verify(gates, INPUTS)
    (run / "crown23.witness.json").write_text(json.dumps(gates, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
