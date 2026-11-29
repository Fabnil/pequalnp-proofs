"""Compare Desk matrices with existing Lean bounds up to twins and relabeling."""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess

from screen_board import TITLE, necessary_lines


STATEMENT = re.compile(
    r"(?P<neg>¬\s*\(\s*|¬\s*)?(?:PEqualNP\.Represents\.)?RepSizeAtMost\s+"
    r"\(fun (?:(?:\(u : Fin (?P<n>[0-9]{1,2})\) \(v : Fin (?P<m>[0-9]{1,2})\))|"
    r"(?:u v : Fin (?P<square>[0-9]{1,2})))\s*=>\s*"
    r"\((?P<mask>[0-9]{1,45})\s*:\s*(?:ℕ|Nat)\)\.testBit\s*"
    r"\([0-9]+\s*\*\s*u\.val\s*\+\s*v\.val\)\)\s*(?P<bound>[0-9]{1,3})"
)


@lru_cache(maxsize=None)
def column_maps(width: int) -> list[tuple[int, ...]]:
    return [
        tuple(sum(1 << dest for j, dest in enumerate(order) if row & (1 << j)) for row in range(1 << width))
        for order in permutations(range(width))
    ]


def matrix(n: int, m: int, mask: int) -> list[list[int]]:
    return [[(mask >> (i * m + j)) & 1 for j in range(m)] for i in range(n)]


def row_bits(row: list[int]) -> int:
    return sum(bit << j for j, bit in enumerate(row))


def canonical(rows: list[list[int]]) -> tuple[int, int, tuple[int, ...]]:
    n, m = len(rows), len(rows[0])
    if n < m:
        return canonical([list(col) for col in zip(*rows)])
    value = [row_bits(row) for row in rows]
    result = min(tuple(sorted(col_map[row] for row in value)) for col_map in column_maps(m))
    if n == m:
        transposed = [row_bits(list(col)) for col in zip(*rows)]
        result = min(result, min(tuple(sorted(col_map[col] for col in transposed)) for col_map in column_maps(m)))
    return n, m, result


def distinct_rows(rows: list[list[int]]) -> tuple[list[list[int]], int, int]:
    patterns = [tuple(row) for row in rows]
    required = necessary_lines([{j for j, bit in enumerate(row) if bit} for row in rows])
    distinct = list(dict.fromkeys(patterns))
    unavoidable = sum(patterns.count(pattern) - 1 for pattern in {patterns[i] for i in required})
    return [list(row) for row in distinct], len(rows) - len(distinct), unavoidable


def contract(rows: list[list[int]]) -> tuple[list[list[int]], int, int]:
    rows, row_extra, row_required = distinct_rows(rows)
    cols, col_extra, col_required = distinct_rows([list(col) for col in zip(*rows)])
    return [list(row) for row in zip(*cols)], row_extra + col_extra, row_required + col_required


def existing_bounds(outside: Path):
    found = subprocess.run(
        ["rg", "-l", r"theorem .*RepSizeAtMost", "-g", "L_meta_*.lean", str(outside)],
        check=True, capture_output=True, text=True,
    ).stdout
    upper, lower = {}, {}
    for name in found.splitlines():
        proof = Path(name)
        theorem = "theorem PEqualNP.Outside." + proof.stem
        content = proof.read_text(encoding="utf-8").rpartition(theorem)[2]
        declaration = content.partition(":=")[0]
        if any(token in declaration for token in ("∀", "→", "↔")):
            continue
        for match in STATEMENT.finditer(declaration):
            n = int(match["n"] or match["square"])
            m = int(match["m"] or match["square"])
            if not n or not m or min(n, m) > 5 or max(n, m) > 8:
                continue
            mask, bound = int(match["mask"]), int(match["bound"])
            key = canonical(matrix(n, m, mask))
            record = (bound, proof.stem, n, m, mask)
            if match["neg"]:
                if key not in lower or bound > lower[key][0]:
                    lower[key] = record
            elif key not in upper or bound < upper[key][0]:
                upper[key] = record
    return upper, lower


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", type=Path)
    parser.add_argument("outside", type=Path)
    args = parser.parse_args()
    upper, lower = existing_bounds(args.outside)
    print(f"Checked matrix classes in snapshot: {len(upper)} upper bounds, {len(lower)} lower bounds")
    board = json.loads(args.board.read_bytes())
    proofs, obstructions = [], []
    for gap in board["gaps"]:
        if not gap.get("offerable") or gap.get("held") or gap.get("kind") != "prove":
            continue
        title = gap.get("title")
        if not isinstance(title, str) or len(title) > 350:
            continue
        match = TITLE.fullmatch(title)
        if match is None or not re.fullmatch(r"L-meta-[0-9]{1,9}", gap["id"]):
            continue
        n, m, mask, budget = map(int, match.groups())
        if not n or not m or min(n, m) > 5 or max(n, m) > 8:
            continue
        rows = matrix(n, m, mask)
        core, lift_cost, needed_contractions = contract(rows)
        for instance, upper_offset, lower_offset in ((rows, 0, 0), (core, lift_cost, needed_contractions)):
            key = canonical(instance)
            if key in upper and upper[key][0] + upper_offset <= budget:
                proofs.append((gap["points"], gap["id"], n, m, mask, budget, upper[key], upper_offset))
            if key in lower and lower[key][0] + lower_offset >= budget:
                obstructions.append((gap["points"], gap["id"], n, m, mask, budget, lower[key], lower_offset))
    print(f"Matched {len(set(proofs))} constructive and {len(set(obstructions))} obstructing bounds")
    for label, records in (("upper", proofs), ("lower", obstructions)):
        for item in sorted(set(records), reverse=True)[:12]:
            print(label, *item)


if __name__ == "__main__":
    main()
