"""Search Desk matrices by evaluating one or two shared gates before a formula."""

from __future__ import annotations

import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
import subprocess

from read_once import bipartite_inputs
from screen_board import TITLE


ROOT = Path(__file__).resolve().parents[1]


def evaluate(wires, gates):
    result = list(wires)
    for op, a, b in gates:
        result.append(result[a] & result[b] if op == "a" else result[a] | result[b])
    return result


def gate_prefixes(rows, cols, length):
    first_gates = [("o", 0, 1), ("o", rows, rows + 1), ("o", 0, rows), ("a", 0, rows)]
    if length == 1:
        yield from ((gate,) for gate in first_gates)
        return
    wires = bipartite_inputs(rows, cols)
    base = len(wires)
    for first in first_gates:
        op, a, b = first
        stabilizer = [p + tuple(rows + j for j in q) + (base,)
                      for p, q in product(permutations(range(rows)), permutations(range(cols)))
                      if {p[i] if i < rows else rows + q[i - rows] for i in (a, b)} == {a, b}]
        values = evaluate(wires, [first])
        for x, y in combinations(range(base + 1), 2):
            if (x, y) != min(tuple(sorted((perm[x], perm[y]))) for perm in stabilizer):
                continue
            for second_op, value in (("a", values[x] & values[y]), ("o", values[x] | values[y])):
                if value != 0 and value not in values:
                    yield first, (second_op, x, y)


def placements(width, used):
    for placed in permutations(range(width), len(used)):
        ordered = dict(zip(used, placed))
        rest = iter(i for i in range(width) if i not in placed)
        yield tuple(ordered[i] if i in ordered else next(rest) for i in range(width))


def permute_table(mask, rows, columns):
    width = len(columns)
    return sum(((mask >> (y * width + z)) & 1) << (i * width + j)
               for i, y in enumerate(rows) for j, z in enumerate(columns))


def tasks(board, rows, cols):
    chosen = []
    for gap in board["gaps"]:
        if not gap.get("offerable"):
            continue
        unit = re.fullmatch(r"L-meta-\d{1,9}", gap["id"])
        title = TITLE.fullmatch(gap["title"])
        if unit and title:
            n, m, table, budget = map(int, title.groups())
            if (n, m) == (rows, cols) and table < 1 << (rows * cols):
                chosen.append((unit[0], table, budget))
    return chosen


def search(board, rows, cols, prefix_length, first_only):
    selected = tasks(board, rows, cols)
    if not selected:
        return
    depth = min(11, max(budget for _, _, budget in selected) - prefix_length)
    inputs = bipartite_inputs(rows, cols)
    yielded = set()
    print(f"{rows}x{cols}: {len(selected)} targets; {prefix_length} gates before the formula", flush=True)
    for index, prefix in enumerate(gate_prefixes(rows, cols, prefix_length), 1):
        raw = {i for _, a, b in prefix for i in (a, b) if i < rows + cols}
        layouts = list(product(placements(rows, sorted(i for i in raw if i < rows)),
                               placements(cols, sorted(i - rows for i in raw if i >= rows))))
        queries = []
        for unit, target, budget in selected:
            if unit in yielded or budget < prefix_length:
                continue
            seen = set()
            for left, right in layouts:
                mask = permute_table(target, left, right)
                if mask not in seen:
                    seen.add(mask)
                    queries.append((unit, target, budget, mask, left + tuple(rows + j for j in right)))
        if not queries:
            return
        demand = "".join(f"{i} {mask} {budget}\n" for i, (_, _, budget, mask, _) in enumerate(queries))
        args = [str(ROOT / ".pnp-local/bin/bipartite_formulas"), str(rows), str(cols), str(depth)]
        args.extend(str(value) for gate in prefix for value in gate)
        try:
            job = subprocess.run(args, input=demand, text=True, capture_output=True, timeout=25, check=True)
        except subprocess.TimeoutExpired:
            print(f"  prefix {index} exceeded 25 seconds", flush=True)
            continue
        for line in job.stdout.splitlines():
            fields = line.split()
            key, mask, limit, output = map(int, fields[:4])
            unit, target, budget, expected, permutation = queries[key]
            if unit in yielded:
                continue

            def original(wire):
                return permutation[wire] if wire < len(permutation) else wire

            code = [(fields[i], original(int(fields[i + 1])), original(int(fields[i + 2])))
                    for i in range(4, len(fields), 3)]
            output = original(output)
            if mask != expected or limit != budget or len(code) > budget or evaluate(inputs, code)[output] != target:
                raise ValueError(f"Invalid candidate for {unit}")
            yielded.add(unit)
            print(f"  {unit}: {len(code)} gates", flush=True)
            yield {"id": unit, "rows": rows, "cols": cols, "mask": target, "budget": budget,
                   "gates": code, "output": output}
            if first_only:
                return
    print(f"{rows}x{cols}: {len(yielded)} witnesses for prefixes of length {prefix_length}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--gates", type=int, choices=(1, 2), default=1)
    parser.add_argument("--first", action="store_true")
    args = parser.parse_args()
    board = json.loads(args.board.read_bytes())
    answers = []
    for rows, columns in ((4, 5), (3, 6)):
        answers.extend(search(board, rows, columns, args.gates, args.first))
        if args.first and answers:
            break
    args.output.write_text(json.dumps(answers, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
