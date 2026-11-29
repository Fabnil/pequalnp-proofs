"""Find a small cover of a Boolean matrix's zero cells by all-zero rectangles."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess


def indices(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def maximal_rectangles(zeros: list[int], width: int) -> list[tuple[list[int], int]]:
    # The common zero columns of a set of rows are an intersection of
    # row masks. Include all rows containing those columns to close it.
    columns = {(1 << width) - 1}
    for row in zeros:
        columns.update({old & row for old in columns})
        if len(columns) > 120_000:
            raise SystemExit("Stopped enumerating after 120,000 distinct intersections")
    return [
        ([i for i, row in enumerate(zeros) if row & cols == cols], cols)
        for cols in sorted(columns)
        if cols and any(row & cols == cols for row in zeros)
    ]


def greedy(coverage: list[int], target: int) -> list[int]:
    chosen: list[int] = []
    missing = target
    while missing:
        index = max(range(len(coverage)), key=lambda i: bin(coverage[i] & missing).count("1"))
        chosen.append(index)
        missing &= ~coverage[index]
    return chosen


def bounded_cover(coverage: list[int], target: int, limit: int, timeout: int) -> list[int]:
    if sum(bin(rectangle).count("1") for rectangle in coverage) > 1_000_000:
        raise SystemExit("The set cover has more than one million incidence literals")
    variables = [f"r{i}" for i in range(len(coverage))]
    options = {cell: [] for cell in indices(target)}
    for i, rectangle in enumerate(coverage):
        for cell in indices(rectangle):
            options[cell].append(variables[i])
    lines = [f"(set-option :timeout {timeout * 1000})"]
    lines.extend(f"(declare-fun {v} () Bool)" for v in variables)
    lines.extend(f"(assert (or {' '.join(choice)}))" for choice in options.values())
    lines += [
        f"(assert ((_ at-most {limit}) {' '.join(variables)}))",
        "(check-sat)",
        f"(get-value ({' '.join(variables)}))",
    ]
    process = subprocess.run(
        ["/opt/homebrew/bin/z3", "-in", "-memory:900"],
        input="\n".join(lines), text=True, capture_output=True, timeout=timeout + 8,
    )
    status = process.stdout.splitlines()[0] if process.stdout else ""
    if status not in ("sat", "unsat", "unknown"):
        raise SystemExit(process.stdout[:600] or process.stderr[:600])
    if status != "sat":
        raise SystemExit(status)
    return [int(i) for i in re.findall(r"\(r([0-9]+) true\)", process.stdout)]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path, help="JSON list of row bitmasks marking the one cells")
    parser.add_argument("columns", type=int)
    parser.add_argument("budget", type=int)
    parser.add_argument("--timeout", type=int, default=70)
    args = parser.parse_args()
    ones = json.loads(args.matrix.read_bytes())
    if not (1 <= args.columns <= 64 and isinstance(ones, list) and 1 <= len(ones) <= 64):
        parser.error("expected a matrix with 1 to 64 rows and columns")
    full = (1 << args.columns) - 1
    if args.budget < 0 or args.timeout < 1 or any(type(x) is not int or x < 0 or x > full for x in ones):
        parser.error("invalid row bitmask, budget or timeout")

    zeros = [full ^ row for row in ones]
    rectangles = maximal_rectangles(zeros, args.columns)
    target = sum(row << (i * args.columns) for i, row in enumerate(zeros))
    coverage = [sum(cols << (i * args.columns) for i in rows) for rows, cols in rectangles]
    chosen = greedy(coverage, target)
    if len(chosen) > args.budget:
        chosen = bounded_cover(coverage, target, args.budget, args.timeout)
    union = 0
    for i in chosen:
        union |= coverage[i]
    if union != target or len(chosen) > args.budget:
        raise SystemExit("The solver's output did not cover the zeros within the stated budget")
    print(json.dumps([(rectangles[i][0], list(indices(rectangles[i][1]))) for i in chosen]))


if __name__ == "__main__":
    main()
