"""Find Desk statements approachable by relabeling circuits already in the checkout."""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess

from circuit_search import two_lit_instance
from formula_catalog import TITLE


GATE = re.compile(
    r"(?:\{\s*op\s*:=\s*)?(?:PEqualNP\.CircuitLowerBounds\.)?(?:GateOp)?\."
    r"(and|or|not)[\s,]+(?:inputs\s*:=\s*)?\[\s*([0-9,\s]*)\]"
)
RECORD_OUTPUT = re.compile(r"[\s,]*output\s*:=\s*([0-9]{1,5})")
PAIR_OUTPUT = re.compile(r"\s*,\s*([0-9]{1,5})\s*⟩")


def circuits(source: str) -> Iterator[tuple[list[tuple[str, list[int]]], int]]:
    for start in re.finditer(r"gates\s*:=\s*\[|⟨\s*\[\s*⟨\s*(?=(?:PEqualNP\.CircuitLowerBounds\.)?(?:GateOp)?\.)", source):
        beginning = source.index("[", start.start(), start.end())
        depth, end = 1, beginning + 1
        while depth and end < min(len(source), beginning + 9_000):
            depth += (source[end] == "[") - (source[end] == "]")
            end += 1
        if depth:
            continue
        text = source[beginning + 1:end - 1]
        op_matches = list(GATE.finditer(text))
        if not op_matches or len(op_matches) > 14:
            continue
        if re.search(r"[^{}⟨⟩,\s]", GATE.sub("", text)):
            continue
        output_match = RECORD_OUTPUT.match(source, end) or PAIR_OUTPUT.match(source, end)
        if output_match is None:
            continue
        gates = [(m[1], [int(x) for x in re.findall(r"\d{1,5}", m[2])]) for m in op_matches]
        if any(len(operands) > 2 for _, operands in gates):
            continue
        yield gates, int(output_match[1])


def truth(n: int, gates: list[tuple[str, list[int]]], output: int) -> int:
    columns, _ = two_lit_instance(n, 0)
    universe = (1 << (n * (n + 1) // 2)) - 1
    for op, references in gates:
        values = [columns[r] if r < len(columns) else 0 for r in references]
        if op == "and":
            value = universe
            for operand in values:
                value &= operand
        elif op == "or":
            value = 0
            for operand in values:
                value |= operand
        else:
            value = universe ^ (values[0] if values else 0)
        columns.append(value)
    return columns[output] if output < len(columns) else 0


def relabel(n: int, order: tuple[int, ...], gates: list[tuple[str, list[int]]], output: int):
    def wire(i: int) -> int:
        return order[i] if i < n else i

    return [(op, [wire(i) for i in args]) for op, args in gates], wire(output)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", type=Path)
    parser.add_argument("outside", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    board = json.loads(args.board.read_bytes())
    orbit: dict[tuple[int, int], list[tuple[dict, int, bool, tuple[int, ...]]]] = {}
    orders = {n: list(permutations(range(n))) for n in (5, 6)}
    for gap in board["gaps"]:
        if not gap.get("offerable") or gap.get("held") or gap.get("kind") != "prove":
            continue
        title = gap.get("title")
        if not isinstance(title, str) or not re.fullmatch(r"L-meta-[0-9]{1,9}", gap["id"]):
            continue
        match = TITLE.fullmatch(title)
        if not match:
            continue
        n, mask, bound = int(match[1]), int(match[2]), int(match[4])
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        seen: set[int] = set()
        for order in orders[n]:
            table = sum(
                1 << k for k, (i, j) in enumerate(pairs)
                if mask & (1 << (n * min(order[i], order[j]) + max(order[i], order[j])))
            )
            if table in seen:
                continue
            seen.add(table)
            orbit.setdefault((n, table), []).append((gap, bound, match[3].endswith("/NOT"), order))

    listing = subprocess.run(
        ["rg", "-l", r"gates\s*:=\s*\[|⟨\[⟨(?:PEqualNP\.CircuitLowerBounds\.)?(?:GateOp)?\.", "-g", "L_meta_*.lean", str(args.outside)],
        check=True, capture_output=True, text=True,
    ).stdout
    results: dict[str, dict] = {}
    inspected = 0
    for name in listing.splitlines():
        source = Path(name)
        if source.stat().st_size > 500_000:
            continue
        for gates, output in circuits(source.read_text(encoding="utf-8")):
            inspected += 1
            allows_not = any(op == "not" for op, _ in gates)
            for n in (5, 6):
                table = truth(n, gates, output)
                for negate in (False, True):
                    candidate = table ^ ((1 << (n * (n + 1) // 2)) - 1) if negate else table
                    for gap, size, permit_not, order in orbit.get((n, candidate), ()):
                        cost = len(gates) + int(negate)
                        if cost > size or (negate or allows_not) and not permit_not:
                            continue
                        if gap["id"] in results and results[gap["id"]]["size"] <= cost:
                            continue
                        renamed, final = relabel(n, order, gates, output)
                        if negate:
                            renamed.append(("not", [final if final < n + len(gates) else n + len(gates) + 1]))
                            final = n + len(gates)
                        results[gap["id"]] = {
                            "unit": gap["id"], "points": gap["points"], "source": source.stem,
                            "size": cost, "gates": renamed, "output": final, "inputs": n,
                        }
    ranked = sorted(results.values(), key=lambda x: (-x["points"], x["unit"]))
    args.output.write_text(json.dumps(ranked, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{inspected} explicit circuit lists screened, {len(ranked)} candidate units")
    for item in ranked[:12]:
        print(item["unit"], item["points"], item["size"], item["source"])


if __name__ == "__main__":
    main()
