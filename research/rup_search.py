"""Search short RUP traces for small pigeonhole formulas."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import random


def pigeonhole(holes: int) -> list[int]:
    def lit(pigeon: int, hole: int, negative: bool = False) -> int:
        return 1 << (2 * (holes * pigeon + hole) + int(negative))

    return [sum(lit(p, h) for h in range(holes)) for p in range(holes + 1)] + [
        lit(p, h, True) | lit(q, h, True)
        for p, q in combinations(range(holes + 1), 2)
        for h in range(holes)
    ]


def bits(mask: int):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def negated(mask: int) -> int:
    good = 0x5555555555555555
    return ((mask & good) << 1) | ((mask >> 1) & good)


def propagate(db: list[int], assigned: int, trail: list[tuple[int, int]]) -> tuple[int, int | None]:
    while True:
        before = assigned
        false = negated(assigned)
        for clause in db:
            if clause & assigned:
                continue
            remainder = clause & ~false
            if remainder == 0:
                return assigned, clause
            if remainder & (remainder - 1) == 0:
                assigned |= remainder
                false |= negated(remainder)
                trail.append((remainder.bit_length() - 1, clause))
        if assigned == before:
            return assigned, None


def is_rup(db: list[int], clause: int) -> bool:
    return propagate(db, negated(clause), [])[1] is not None


def minimize_rup(db: list[int], clause: int, rng: random.Random) -> int:
    literals = list(bits(clause))
    rng.shuffle(literals)
    for literal in literals:
        trial = clause ^ (1 << literal)
        if is_rup(db, trial):
            clause = trial
    return clause


def learn(
    db: list[int], trail: list[tuple[int, int]], conflict: int, rng: random.Random
) -> int:
    candidates = [conflict]
    for literal, reason in reversed(trail):
        pivot = 1 << (literal ^ 1)
        if reason != 0 and conflict & pivot:
            conflict = (conflict ^ pivot) | (reason ^ (1 << literal))
            candidates.append(conflict)
    fresh = [c for c in candidates if c not in db]
    if not fresh:
        raise ValueError("Conflict analysis failed to obtain a fresh clause")
    clause = min(fresh, key=lambda c: (bin(c).count("1") + rng.random() * 2.4, rng.random()))
    return minimize_rup(db, clause, rng)


def run(
    holes: int,
    cap: int,
    rng: random.Random,
    lookahead: bool,
    *,
    prefix: tuple[int, ...] = (),
) -> list[int] | None:
    base = pigeonhole(holes)
    rng.shuffle(base)
    db = [*base, *prefix]
    proof = list(prefix)
    activity = [0.0] * (holes * (holes + 1))
    focus = rng.uniform(0, 2.0)
    positive_rate = rng.uniform(0.35, 0.98)
    recency = rng.uniform(0.3, 1.6)
    expansion = rng.uniform(0.15, 2.8)
    prioritize = rng.uniform(0.5, 3.0)
    for clause in prefix:
        activity = [weight * 0.72 for weight in activity]
        for literal in bits(clause):
            activity[literal // 2] += 1.0
    for _ in range(len(prefix), cap):
        trail: list[tuple[int, int]] = []
        assigned = 0
        decisions = 0
        while True:
            assigned, conflict = propagate(db, assigned, trail)
            if conflict is not None:
                break
            decided = assigned | negated(assigned)
            available = [i for i in range(len(activity)) if not decided & (1 << (2 * i))]
            if not available:
                raise ValueError("Found an assignment satisfying a pigeonhole formula")
            if lookahead:
                best = float("-inf")
                literal = 2 * available[0]
                for i in available:
                    for sign in (0, 1):
                        index = 2 * i + sign
                        reached, failed = propagate(db, assigned | (1 << index), [])
                        score = (
                            (20.0 if failed is not None else 0.0) +
                            expansion * bin(reached ^ assigned).count("1") +
                            recency * activity[i] + (prioritize if sign == 0 else 0.0) +
                            rng.random() * focus
                        )
                        if score > best:
                            literal, best = index, score
            else:
                i = max(available, key=lambda x: rng.random() * focus + recency * activity[x])
                literal = 2 * i + int(rng.random() >= positive_rate)
            assigned |= 1 << literal
            trail.append((literal, 0))
            decisions += 1
        clause = learn(db, trail, conflict, rng) if decisions else 0
        proof.append(clause)
        if clause == 0:
            return proof
        db.append(clause)
        activity = [weight * 0.72 for weight in activity]
        for literal in bits(clause):
            activity[literal // 2] += 1.0
    return None


def verify(holes: int, proof: list[int]) -> bool:
    db = pigeonhole(holes)
    for clause in proof:
        if not is_rup(db, clause):
            return False
        db.append(clause)
    return bool(proof and proof[-1] == 0)


def trim(holes: int, proof: list[int], rng: random.Random) -> list[int]:
    db = pigeonhole(holes)
    result = []
    for clause in proof:
        clause = minimize_rup(db, clause, rng)
        result.append(clause)
        if clause == 0:
            break
        db.append(clause)
    order = list(range(len(result) - 1))
    rng.shuffle(order)
    removed = set()
    for i in order:
        trial = [c for j, c in enumerate(result) if i != j and j not in removed]
        if verify(holes, trial):
            removed.add(i)
    return [c for i, c in enumerate(result) if i not in removed]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("holes", type=int, choices=(2, 3, 4, 5))
    parser.add_argument("budget", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--runs", type=int, default=100)
    parser.add_argument("--seed", type=int, default=9248)
    parser.add_argument("--lookahead", action="store_true")
    args = parser.parse_args()
    if args.budget < 1 or args.runs < 1:
        parser.error("budget and runs must be positive")
    cap = args.budget
    rng = random.Random(args.seed)
    for trial in range(args.runs):
        proof = run(args.holes, cap, rng, args.lookahead)
        if proof is None:
            continue
        if not verify(args.holes, proof):
            raise SystemExit("Internal proof validation failed")
        cap = len(proof) - 1
        args.output.write_text(json.dumps(proof) + "\n", encoding="utf-8")
        print(f"Run {trial + 1}: checked {len(proof)} RUP lines", flush=True)
        if cap == 0:
            break


if __name__ == "__main__":
    main()
