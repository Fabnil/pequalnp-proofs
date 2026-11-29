"""Prioritize valid learned clauses by the stable partial assignments they eliminate."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import random

from rup_search import bits, is_rup, negated, pigeonhole, trim, verify


def frame(holes: int, rng: random.Random) -> int:
    occupied = rng.sample(list(range(holes)), rng.randrange(holes - 1))
    owners = {hole: rng.randrange(holes + 1) for hole in occupied}
    free = [h for h in range(holes) if h not in owners]
    assignment = 0
    for row in range(holes + 1):
        has_hole = row in owners.values()
        unknown = set(rng.sample(free, rng.randint(0 if has_hole else 2, len(free))))
        for h in range(holes):
            if h in unknown:
                continue
            assignment |= 1 << (2 * (row * holes + h) + (owners.get(h) != row))
    return assignment


def sample_bank(holes: int, count: int, rng: random.Random) -> list[int]:
    bank = {0}
    for _ in range(count):
        bank.add(frame(holes, rng))
    return sorted(bank)


def count(mask: int) -> int:
    return bin(mask).count("1")


def catalogue(holes: int, bank: list[int], width: int) -> list[tuple[int, int, int]]:
    base = pigeonhole(holes)
    literals = 2 * holes * (holes + 1)
    universe = (1 << len(bank)) - 1
    true_frames = [sum(1 << j for j, frame in enumerate(bank) if frame & (1 << i)) for i in range(literals)]
    open_frames = [universe ^ (true_frames[i] | true_frames[i ^ 1]) for i in range(literals)]
    records = []
    for n in range(1, width + 1):
        for combination in combinations(range(literals), n):
            clause = sum(1 << i for i in combination)
            if clause & negated(clause) or any(c & clause == c for c in base):
                continue
            satisfied = open_any = open_two = 0
            for i in combination:
                satisfied |= true_frames[i]
                open_two |= open_any & open_frames[i]
                open_any |= open_frames[i]
            unit = open_any & ~(open_two | satisfied)
            dead = universe ^ (open_any | satisfied)
            records.append((clause, unit, dead))
    return records


def find_trace(
    holes: int, catalogue: list[tuple[int, int, int]], size: int,
    nframes: int, rng: random.Random, prefix: list[int], unit_lookup: dict[int, int],
) -> list[int] | None:
    base = pigeonhole(holes)
    db = base + prefix
    learnt = prefix[:]
    included = set(prefix)
    live = (1 << nframes) - 1
    for clause in prefix:
        live &= ~unit_lookup.get(clause, 0)
    unit_candidates = [r for r in catalogue if r[0] & (r[0] - 1) == 0]
    focus = rng.uniform(0.3, 3.2)
    randomization = rng.uniform(0.07, 0.55)
    width_penalty = rng.uniform(0.4, 3.2)
    target = 0
    for _ in range(len(prefix), size):
        if is_rup(db, 0):
            return [*learnt, 0]
        if not (target & live):
            ranked = sorted((count(dead & live), rng.random(), dead)
                            for clause, _, dead in unit_candidates if clause not in included)
            if ranked:
                target = ranked[rng.randrange(min(4, len(ranked)))][2]
        models = target & live
        candidates = []
        for clause, unit, dead in catalogue:
            if dead & live or clause in included:
                continue
            removed = unit & live
            if not removed and live:
                continue
            score = (
                (count(removed) + focus * count(removed & models)) * (1 + rng.random() * randomization)
                - width_penalty * count(clause)
            )
            candidates.append((score, clause, unit))
        for _, clause, unit in sorted(candidates, reverse=True):
            if not is_rup(db, clause):
                continue
            db.append(clause)
            learnt.append(clause)
            included.add(clause)
            live &= ~unit
            break
        else:
            return None
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("holes", type=int, choices=(3, 4))
    parser.add_argument("budget", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frames", type=int, default=1200)
    parser.add_argument("--width", type=int, choices=(3, 4), default=3)
    parser.add_argument("--runs", type=int, default=35)
    parser.add_argument("--initial", type=Path, help="explicitly verified learned clauses ending in zero")
    args = parser.parse_args()
    if args.budget < 1 or not 1 <= args.frames <= 4000 or args.runs < 1:
        parser.error("invalid budget, frames or number of runs")
    rng = random.Random(9237)
    bank = sample_bank(args.holes, args.frames, rng)
    clauses = catalogue(args.holes, bank, args.width)
    print(f"{len(bank)} frames, {len(clauses)} candidate clauses", flush=True)
    cap = args.budget
    best = json.loads(args.initial.read_bytes()) if args.initial else []
    if best and not verify(args.holes, best):
        parser.error("initial trace does not verify")
    unit_lookup = {clause: unit for clause, unit, _ in clauses}
    for trial in range(args.runs):
        prefix = best[:rng.randrange(min(len(best), cap))] if best and rng.random() < 0.83 else []
        proof = find_trace(args.holes, clauses, cap, len(bank), rng, prefix, unit_lookup)
        if proof is None:
            continue
        proof = trim(args.holes, proof, rng)
        if not verify(args.holes, proof):
            raise SystemExit("Invalid RUP trace")
        if best and len(best) <= len(proof):
            continue
        args.output.write_text(json.dumps(proof) + "\n", encoding="utf-8")
        print(f"Trial {trial + 1}: verified {len(proof)} RUP clauses")
        best = proof
        cap = min(args.budget, len(proof) + 1)
        if len(proof) == 1:
            break


if __name__ == "__main__":
    main()
