"""Bounded RUP synthesis with an acyclic unit-propagation witness on each line."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

from rup_frames import all_of, any_of
from rup_search import pigeonhole, verify


def encode(holes: int, length: int, timeout: int) -> str:
    n = holes * (holes + 1)
    width = 2 * n
    rank_width = (n + 1).bit_length()
    infinity = (1 << rank_width) - 1

    def bv(value: int, w: int) -> str:
        return f"(_ bv{value} {w})"

    def finite(rank: str) -> str:
        return f"(bvule {rank} {bv(n, rank_width)})"

    def contains(mask: str, i: int) -> str:
        return f"(= ((_ extract {i} {i}) {mask}) #b1)"

    def subset(mask: str, allowed: str) -> str:
        return f"(= (bvand {mask} {allowed}) {mask})"

    def pack(words: list[str]) -> str:
        return f"(concat {' '.join(reversed(words))})"

    base = pigeonhole(holes)
    statements = [f"C{i}" for i in range(length - 1)]
    lines = ["(set-logic QF_BV)", f"(set-option :timeout {timeout * 1000})"]
    lines.extend(f"(declare-fun {c} () (_ BitVec {width}))" for c in statements)
    for t, statement in enumerate([*statements, bv(0, width)]):
        ranks = [f"r{t}_{i}" for i in range(n)]
        signs = [f"p{t}_{i}" for i in range(n)]
        for i, (rank, sign) in enumerate(zip(ranks, signs)):
            positive, negative = contains(statement, 2 * i), contains(statement, 2 * i + 1)
            lines += [
                f"(declare-fun {rank} () (_ BitVec {rank_width}))",
                f"(declare-fun {sign} () Bool)",
                f"(assert (or {finite(rank)} (= {rank} {bv(infinity, rank_width)})))",
                f"(assert (not (and {positive} {negative})))",
                f"(assert (= (= {rank} {bv(0, rank_width)}) (or {positive} {negative})))",
                f"(assert (=> {positive} (not {sign})))",
                f"(assert (=> {negative} {sign}))",
            ]
        for i, (rank, sign) in enumerate(zip(ranks, signs)):
            # Only the target literal and literals falsified at a strictly
            # smaller rank may occur in a reason for this assignment.
            mask = f"allowed{t}_{i}"
            words = [
                f"(ite {other_sign} #b01 #b10)" if j == i else
                f"(ite (bvult {other_rank} {rank}) (ite {other_sign} #b10 #b01) #b00)"
                for j, (other_rank, other_sign) in enumerate(zip(ranks, signs))
            ]
            lines.append(f"(define-fun {mask} () (_ BitVec {width}) {pack(words)})")
            reasons = [subset(bv(clause, width), mask) for clause in base if clause & (3 << (2 * i))]
            for prior in statements[:t]:
                assigned = f"(ite {sign} {contains(prior, 2 * i)} {contains(prior, 2 * i + 1)})"
                reasons.append(all_of([assigned, subset(prior, mask)]))
            derived = all_of([finite(rank), f"(not (= {rank} {bv(0, rank_width)}))"])
            lines.append(f"(assert (=> {derived} {any_of(reasons)}))")
        false = f"false{t}"
        words = [f"(ite {finite(rank)} (ite {sign} #b10 #b01) #b00)" for rank, sign in zip(ranks, signs)]
        lines.append(f"(define-fun {false} () (_ BitVec {width}) {pack(words)})")
        known = [bv(clause, width) for clause in base] + statements[:t]
        lines.append(f"(assert {any_of([subset(d, false) for d in known])})")
    return "\n".join([*lines, "(check-sat)", f"(get-value ({' '.join(statements)}))"])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("holes", type=int, choices=(2, 3, 4))
    parser.add_argument("budget", type=int, choices=range(2, 25))
    parser.add_argument("output", type=Path)
    parser.add_argument("--timeout", type=int, default=85)
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("timeout must be positive")
    smt = encode(args.holes, args.budget, args.timeout)
    result = subprocess.run(
        ["/opt/homebrew/bin/z3", "-in", "-memory:900"], input=smt, text=True,
        capture_output=True, timeout=args.timeout + 12,
    )
    status = result.stdout.splitlines()[0] if result.stdout else ""
    if status in {"unsat", "unknown"}:
        print(status)
        return
    if status != "sat":
        raise SystemExit((result.stdout or result.stderr)[:1000])
    values = dict(re.findall(r"\((C[0-9]+) (#x[0-9A-Fa-f]+|#b[01]+)\)", result.stdout))
    proof = []
    for i in range(args.budget - 1):
        value = values[f"C{i}"]
        proof.append(int(value[2:], 16 if value.startswith("#x") else 2))
    proof.append(0)
    proof = proof[:proof.index(0) + 1]
    if not verify(args.holes, proof):
        raise SystemExit("Invalid returned RUP trace")
    args.output.write_text(json.dumps(proof) + "\n", encoding="utf-8")
    print(f"Verified {len(proof)} RUP clauses")


if __name__ == "__main__":
    main()
