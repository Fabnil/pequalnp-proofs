"""Resynthesize the two-rectangle gates of the checked L-meta-20578 circuit."""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import re


ROOT = Path(__file__).resolve().parents[1]
DIM = 32
LOW = (1 << DIM) - 1
BASE = 2 * DIM
FULL = (1 << (DIM * DIM)) - 1


def parse_codes(file: Path) -> list[tuple[int, int, int]]:
    source = file.read_text(encoding="utf-8")
    block = source.split("let codes", 1)[1].split("let C", 1)[0]
    triples = re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", block)
    return [tuple(map(int, cell)) for cell in triples]


def parse_rows(file: Path) -> list[int]:
    source = json.loads(file.read_text(encoding="utf-8"))
    row = next(gap for gap in source["gaps"] if gap["id"] == "L-meta-20580")
    masks = [int(m, 16) for m in re.findall(r"0x[0-9a-f]+", row["statement"])]
    if len(masks) != DIM or any(mask > LOW for mask in masks):
        raise ValueError("Expected 32 rows of 32 bits")
    return masks


def truth_tables(codes: list[tuple[int, int, int]], flip: int | None = None) -> list[int]:
    rows = [LOW << (DIM * row) for row in range(DIM)]
    stride = sum(1 << (DIM * row) for row in range(DIM))
    wires = rows + [stride << col for col in range(DIM)]
    for op, a, b in codes:
        if op == 0:
            value = wires[a] & wires[b]
        elif op == 1:
            value = wires[a] | wires[b]
        else:
            value = FULL ^ wires[a]
        wires.append(FULL ^ value if len(wires) == flip else value)
    return wires


def evaluate(codes: list[tuple[int, int, int]], output: int) -> int:
    return truth_tables(codes)[output]


def rectangles(codes: list[tuple[int, int, int]]) -> tuple[
    list[tuple[int, int]], list[tuple[int, int]]
]:
    supports = [1 << j for j in range(BASE)]
    blocks = []
    pairs = []
    for op, a, b in codes:
        if op == 1:
            supports.append(supports[a] | supports[b])
            continue
        left_row, left_col = supports[a] & LOW, supports[a] >> DIM
        right_row, right_col = supports[b] & LOW, supports[b] >> DIM
        if (left_row & right_row) or (left_col & right_col):
            raise ValueError("An AND gate has overlapping row or column supports")
        pairs.append((len(blocks), len(blocks) + 1))
        blocks.extend(((left_row, right_col), (right_row, left_col)))
        supports.append(0)
    return blocks, pairs


def bits(mask: int):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def consume_output(
    code: list[tuple[int, int, int]], output: int,
) -> tuple[list[tuple[int, int, int]], int]:
    needed = {output}
    for index in range(len(code) - 1, -1, -1):
        if BASE + index in needed:
            needed.update(code[index][1:])
    assigned = {i: i for i in range(BASE)}
    compact: list[tuple[int, int, int]] = []
    for index, (op, a, b) in enumerate(code, BASE):
        if index in needed:
            assigned[index] = BASE + len(compact)
            compact.append((op, assigned[a], assigned[b]))
    return compact, assigned[output]


def synthesize(
    rects: list[tuple[int, int]], pairs: list[tuple[int, int]], rng: random.Random,
    library: list[tuple[int, int, int]],
) -> tuple[list[tuple[int, int, int]], int]:
    code = library.copy()
    support = [1 << i for i in range(BASE)]
    for _, a, b in library:
        support.append(support[a] | support[b])
    existing = {mask: i for i, mask in enumerate(support)}

    def initial_term(mask: int) -> set[int]:
        if not library:
            return set(bits(mask))
        available = [(m, i) for m, i in existing.items() if m & mask == m]
        term = set()
        remaining = mask
        while remaining:
            block, wire = max(available, key=lambda pair: bin(pair[0] & remaining).count("1"))
            term.add(wire)
            remaining &= ~block
        return term

    terms: list[set[int]] = []
    for i, j in pairs:
        a, b = rects[i], rects[j]
        terms.extend((initial_term(a[0] | (b[1] << DIM)), initial_term(b[0] | (a[1] << DIM))))

    def union(a: int, b: int) -> int:
        mask = support[a] | support[b]
        known = existing.get(mask)
        if known is not None:
            return known
        wire = len(support)
        code.append((1, a, b))
        existing[mask] = wire
        support.append(mask)
        return wire

    while True:
        counts = Counter(pair for term in terms for pair in combinations(sorted(term), 2))
        if not counts:
            break
        gain = max(counts.values())
        if gain <= 1:
            break
        options = sorted(pair for pair, count in counts.items() if count == gain)
        a, b = rng.choice(options)
        wire = union(a, b)
        for term in terms:
            if a in term and b in term:
                term.difference_update((a, b))
                term.add(wire)

    values: list[int] = []
    for term in terms:
        live = sorted(term)
        if not live:
            raise ValueError("Empty clause in the paired cover")
        while len(live) > 1:
            a, b = live[:2]
            live = live[2:] + [union(a, b)]
        values.append(live[0])

    leaves = []
    for a, b in zip(values[::2], values[1::2]):
        leaves.append(BASE + len(code))
        code.append((0, a, b))
    result = leaves[0]
    for item in leaves[1:]:
        wire = BASE + len(code)
        code.append((1, result, item))
        result = wire
    return consume_output(code, result)


def rewire(
    rects: list[tuple[int, int]], pairs: list[tuple[int, int]], rng: random.Random,
) -> list[tuple[int, int]]:
    proposal = pairs.copy()
    for _ in range(24):
        i, j = rng.sample(range(len(pairs)), 2)
        a, b = pairs[i]
        c, d = pairs[j]
        if rng.randrange(2):
            c, d = d, c
        if any(
            rects[x][0] & rects[y][0] or rects[x][1] & rects[y][1]
            for x, y in ((a, c), (b, d))
        ):
            continue
        proposal[i], proposal[j] = (a, c), (b, d)
        return proposal
    return proposal


def footprint(rectangle: tuple[int, int]) -> int:
    row_set, col_set = rectangle
    return sum(col_set << (DIM * i) for i in bits(row_set))


def trim(rects: list[tuple[int, int]], rng: random.Random) -> list[tuple[int, int]]:
    footprints = list(map(footprint, rects))
    order = list(range(len(rects)))
    rng.shuffle(order)
    for index in order:
        if not footprints[index]:
            continue
        remaining = 0
        for j, support in enumerate(footprints):
            if j != index:
                remaining |= support
        unique = footprints[index] & ~remaining
        if not unique:
            continue
        keep_r, keep_c = 0, 0
        for i in bits(unique):
            keep_r |= 1 << (i // DIM)
            keep_c |= 1 << (i % DIM)
        if (keep_r, keep_c) != rects[index]:
            proposal = rects.copy()
            proposal[index] = (keep_r, keep_c)
            return proposal
    return rects


def grow(
    rects: list[tuple[int, int]], pairs: list[tuple[int, int]],
    rows: list[int], cols: list[int], rng: random.Random,
) -> list[tuple[int, int]]:
    partners = {a: b for i, j in pairs for a, b in ((i, j), (j, i))}
    order = list(range(len(rects)))
    rng.shuffle(order)
    for i in order:
        row_set, col_set = rects[i]
        if not row_set or not col_set:
            continue
        blocked_r, blocked_c = rects[partners[i]]
        candidates = [(row_set | (1 << row), col_set)
                      for row in bits(LOW & ~(blocked_r | row_set))
                      if rows[row] & col_set == col_set]
        candidates += [(row_set, col_set | (1 << col))
                       for col in bits(LOW & ~(blocked_c | col_set))
                       if cols[col] & row_set == row_set]
        if candidates:
            proposal = rects.copy()
            proposal[i] = rng.choice(candidates)
            return proposal
    return rects


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=400)
    parser.add_argument("--seed", type=int, default=18259)
    args = parser.parse_args()
    code = parse_codes(ROOT / "pequalnp-proofs/lean/PEqualNP/Outside/L_meta_20578.lean")
    rows = parse_rows(ROOT / ".pnp-local/public/L-meta-20580.row.json")
    target = sum(mask << (DIM * row) for row, mask in enumerate(rows))
    original_out = BASE + len(code) - 1
    if evaluate(code, original_out) != target:
        raise ValueError("The starting witness does not represent the given matrix")
    original_rects, original_pairs = rectangles(code)
    rects = original_rects
    pairs = original_pairs
    library = code[:next(i for i, (op, _, _) in enumerate(code) if op == 0)]
    cols = [sum(((row >> i) & 1) << j for j, row in enumerate(rows)) for i in range(DIM)]
    best_cost = best_seen = len(code)
    rng = random.Random(args.seed)
    path = ROOT / ".pnp-local/runs/L-meta-20580.candidate.json"
    if path.exists():
        prior = json.loads(path.read_text(encoding="utf-8"))
        if evaluate(prior["codes"], prior["output"]) != target:
            raise ValueError("The saved witness does not represent the given matrix")
        best_seen = min(best_seen, len(prior["codes"]))

    for run in range(args.runs):
        if run % 100 == 0:
            rects, pairs, best_cost = original_rects, original_pairs, len(code)
        new_rects, new_pairs = rects, pairs
        operation = run % 4
        if operation == 0:
            new_rects = trim(rects, rng)
        elif operation == 1:
            new_rects = grow(rects, pairs, rows, cols, rng)
        elif operation == 2:
            new_pairs = rewire(rects, pairs, rng)
        fresh, output = synthesize(new_rects, new_pairs, rng, library if run % 10 else [])
        cost = len(fresh)
        if cost <= best_cost or rng.random() < 0.025:
            rects, pairs, best_cost = new_rects, new_pairs, cost
        if cost >= best_seen:
            continue
        if evaluate(fresh, output) != target:
            raise ValueError("A candidate failed on the promised inputs")
        best_seen = cost
        path.write_text(json.dumps({"codes": fresh, "output": output}) + "\n", encoding="utf-8")
        print(f"run {run}: {cost} gates", flush=True)

    print(f"Best verified witness: {best_seen} gates", flush=True)


if __name__ == "__main__":
    main()
