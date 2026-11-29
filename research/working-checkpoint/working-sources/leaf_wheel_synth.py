"""Synthesize a size-13 circuit under the proved two leaf constraints."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
from time import monotonic


INPUTS = 8
SIZE = 13
FULL = range(1 << INPUTS)
LEAVES = ((2, 5), (3, 6))
EDGES = [(0, 4), (1, 4), (0, 5), (2, 5), (1, 6), (3, 6), (5, 6),
         (0, 7), (1, 7), (4, 7), (5, 7), (6, 7)]
EDGE_BITS = [(1 << a) | (1 << b) for a, b in EDGES]
ACCEPTED = {x for x in FULL if any(x & pair == pair for pair in EDGE_BITS)}


def lit(value: int, width: int) -> str:
    return f"(_ bv{value} {width})"


def either(terms: list[str]) -> str:
    return f"(or {' '.join(terms)})" if len(terms) > 1 else terms[0]


def test_rows(signed: bool) -> set[int]:
    independent = set(FULL) - ACCEPTED
    maximal = {x for x in independent if all(x | (1 << v) in ACCEPTED
               for v in range(INPUTS) if not x & (1 << v))}
    guard = {x for x in independent for _, neighbor in LEAVES if x & (1 << neighbor)}
    if not signed:
        guard &= maximal
    return set(EDGE_BITS) | maximal | guard | {0, 255}


def constraints(rows: list[int], signed: bool, seconds: float, minimum_ands: int) -> str:
    width = len(rows)
    wire_bits = [(sum(1 << i for i, x in enumerate(rows) if x & (1 << v)))
                 for v in range(INPUTS)]
    initial = [lit(bits, width) for bits in wire_bits]
    bitvec = lambda value: lit(value, 5)
    lines = ["(set-logic QF_BV)", f"(set-option :timeout {int(seconds * 1000)})"]
    use = {v: [] for v in range(INPUTS + SIZE - 1)}

    for leaf, _ in LEAVES:
        lines.append(f"(declare-const leaf{leaf} (_ BitVec 5))")
        lines.append(f"(assert (bvult leaf{leaf} {bitvec(SIZE)}))")
    lines.append("(assert (bvult leaf2 leaf3))")

    for i in range(SIZE):
        left, right, join, negation = f"a{i}", f"b{i}", f"j{i}", f"n{i}"
        va, vb, out = f"va{i}", f"vb{i}", f"o{i}"
        for operand in (left, right):
            lines.append(f"(declare-const {operand} (_ BitVec 5))")
            lines.append(f"(assert (bvult {operand} {bitvec(INPUTS + i)}))")
        for word in (va, vb, out):
            lines.append(f"(declare-const {word} (_ BitVec {width}))")
        for flag in (join, negation):
            lines.append(f"(declare-const {flag} Bool)")
        if signed and i != SIZE - 1:
            lines.append(f"(assert (ite {negation} (and (= {left} {right}) (not {join})) "
                         f"(bvult {left} {right})))")
        else:
            lines.extend((f"(assert (not {negation}))", f"(assert (bvult {left} {right}))"))

        sources = initial + [f"o{j}" for j in range(i)]
        for v, signal in enumerate(sources):
            is_left = f"(= {left} {bitvec(v)})"
            is_right = f"(= {right} {bitvec(v)})"
            lines.append(f"(assert (=> {is_left} (= {va} {signal})))")
            lines.append(f"(assert (=> {is_right} (= {vb} {signal})))")
            mention = f"(or {is_left} {is_right})"
            use[v].append(mention if v >= INPUTS else f"(and (not {negation}) {mention})")

        lines.append(f"(assert (= {out} (ite {negation} (bvnot {va}) "
                     f"(ite {join} (bvor {va} {vb}) (bvand {va} {vb})))))")
        for leaf, neighbor in LEAVES:
            on_left = f"(= {left} {bitvec(leaf)})"
            on_right = f"(= {right} {bitvec(leaf)})"
            here = f"(= leaf{leaf} {bitvec(i)})"
            lines.append(f"(assert (= {here} (or {on_left} {on_right})))")
            lines.append(f"(assert (=> {here} (and {join} (not {negation}))))")
            guard = sum(1 << j for j, x in enumerate(rows) if x not in ACCEPTED and x & (1 << neighbor))
            if guard:
                for select, peer in ((on_left, vb), (on_right, va)):
                    lines.append(f"(assert (=> {select} (= (bvand {peer} {lit(guard, width)}) {lit(0, width)})))")

    for v, witnesses in use.items():
        lines.append(f"(assert {either(witnesses)})")
    if signed:
        for i, j in combinations(range(SIZE - 1), 2):
            lines.append(f"(assert (or (not n{i}) (not n{j})))")
    if minimum_ands:
        count = "(_ bv0 4)"
        for i in range(SIZE):
            numeral = f"(ite (not (or n{i} j{i})) (_ bv1 4) (_ bv0 4))"
            count = f"(bvadd {count} {numeral})"
        lines.append(f"(assert (bvuge {count} {lit(minimum_ands, 4)}))")
    target = sum(1 << i for i, x in enumerate(rows) if x in ACCEPTED)
    gate_params = " ".join(f"a{i} b{i} j{i} n{i}" for i in range(SIZE))
    lines.extend((f"(assert (= o{SIZE - 1} {lit(target, width)}))", "(check-sat)",
                  f"(get-value ({gate_params}))"))
    return "\n".join(lines) + "\n"


def parse_witness(output: str) -> list[tuple[str, int, int]]:
    result = dict(re.findall(r"\b([abjn]\d+)\s+(#b[01]+|#x[\da-f]+|true|false)\b", output))

    def operand(key: str) -> int:
        v = result[key]
        return int(v[2:], 2 if v.startswith("#b") else 16)

    return [("not" if result[f"n{i}"] == "true" else "or" if result[f"j{i}"] == "true" else "and",
             operand(f"a{i}"), operand(f"b{i}")) for i in range(SIZE)]


def evaluate(circuit: list[tuple[str, int, int]], input_mask: int) -> bool:
    values = [bool(input_mask & (1 << v)) for v in range(INPUTS)]
    for op, a, b in circuit:
        if op == "not":
            values.append(not values[a])
        elif op == "or":
            values.append(values[a] or values[b])
        else:
            values.append(values[a] and values[b])
    return values[-1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--signed", action="store_true")
    parser.add_argument("--all-rows", action="store_true")
    parser.add_argument("--minimum-ands", type=int, default=0)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rows = set(FULL) if args.all_rows else test_rows(args.signed)
    deadline = monotonic() + args.seconds
    while deadline > monotonic() + 1:
        budget = deadline - monotonic()
        query = constraints(sorted(rows), args.signed, budget, args.minimum_ands)
        result = subprocess.run(["/usr/bin/nice", "-n", "10", "/opt/homebrew/bin/z3", "-in", "-memory:500"],
                                input=query, capture_output=True, text=True, timeout=budget + 6)
        verdict = result.stdout.splitlines()[0] if result.stdout else result.stderr[:200]
        print(f"{len(rows)} rows: {verdict}", flush=True)
        if verdict != "sat":
            if verdict not in {"unknown", "unsat"}:
                print(result.stdout[:300], result.stderr[:300])
            return
        circuit = parse_witness(result.stdout)
        failures = {x for x in FULL if evaluate(circuit, x) != (x in ACCEPTED)}
        if not failures:
            args.output.write_text(json.dumps(circuit) + "\n")
            print("Verified witness on all 256 assignments", flush=True)
            return
        assert failures.isdisjoint(rows)
        rows |= failures


if __name__ == "__main__":
    main()
