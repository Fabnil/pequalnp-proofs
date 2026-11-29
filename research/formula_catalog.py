"""Enumerate small formulas on the two-lit promise and recover circuits by sharing subformulas."""

from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re

from circuit_search import two_lit_instance


Expression = tuple[str, int, int]


def enumerate_formulas(
    wires: list[int], width: int, limit: int, allow_not: bool
) -> dict[int, Expression]:
    result: dict[int, Expression] = {mask: ("input", i, 0) for i, mask in enumerate(wires)}
    result[0] = ("input", len(wires) + limit + 1, 0)
    layers = [list(result)]
    all_ones = (1 << width) - 1
    for size in range(1, limit + 1):
        before = len(result)
        layer: list[int] = []
        if allow_not:
            for value in layers[-1]:
                complement = value ^ all_ones
                if complement not in result:
                    result[complement] = ("not", value, 0)
                    layer.append(complement)
        for left_size in range((size + 1) // 2):
            right_size = size - 1 - left_size
            for left in layers[left_size]:
                for right in layers[right_size]:
                    both = left & right
                    if both not in result:
                        result[both] = ("and", left, right)
                        layer.append(both)
                    either = left | right
                    if either not in result:
                        result[either] = ("or", left, right)
                        layer.append(either)
        layers.append(layer)
        assert len(result) - before == len(layer)
    return result


def circuit(expressions: dict[int, Expression], target: int, n: int) -> tuple[list[Expression], int]:
    emitted: dict[int, int] = {}
    gates: list[Expression] = []

    def visit(value: int) -> int:
        if value in emitted:
            return emitted[value]
        op, left, right = expressions[value]
        if op == "input":
            return left
        a = visit(left)
        b = 0 if op == "not" else visit(right)
        index = n + len(gates)
        gates.append((op, a, b))
        emitted[value] = index
        return index

    output = visit(target)
    return gates, output


def factor_output(
    expressions: dict[int, Expression], target: int, width: int, budget: int, negated: bool
) -> dict[int, Expression] | None:
    """Search root factorizations whose children can share precomputed gates."""
    @lru_cache(maxsize=None)
    def footprint(value: int) -> frozenset[int]:
        op, left, right = expressions[value]
        if op == "input":
            return frozenset()
        used = footprint(left) | {value}
        return used if op == "not" else used | footprint(right)

    if target in expressions and len(footprint(target)) <= budget:
        return expressions
    candidates = [x for x in expressions if x != target and len(footprint(x)) < budget]
    for op in ("and", "or"):
        if op == "and":
            filtered = [x for x in candidates if x & target == target and target not in footprint(x)]
        else:
            filtered = [x for x in candidates if x | target == target and target not in footprint(x)]
        for i, a in enumerate(filtered):
            for b in filtered[:i]:
                result = (a & b) if op == "and" else (a | b)
                if result == target and len(footprint(a) | footprint(b)) < budget:
                    return {**expressions, target: (op, a, b)}
    if negated:
        complement = target ^ ((1 << width) - 1)
        child = factor_output(expressions, complement, width, budget - 1, False)
        if child is not None:
            # Both the original and the alternate complement may use the
            # target. In that case the existing target was already cheaper.
            def visits_target(value: int) -> bool:
                if value == target:
                    return True
                op, left, right = child[value]
                return op != "input" and (visits_target(left) or (op != "not" and visits_target(right)))

            if not visits_target(complement):
                return {**child, target: ("not", complement, 0)}
    return None


TITLE = re.compile(
    r"The two-lit function of the graph H on ([56]) points with mask (\d{1,11}) on shared "
    r"wires has an (AND/OR(?:/NOT)?) circuit of fan-in two with at most (\d{1,2}) gates"
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", type=Path)
    parser.add_argument("--max-formula-size", type=int, default=7, choices=range(1, 10))
    parser.add_argument("--inputs", type=int, default=6, choices=(5, 6))
    parser.add_argument("--factor-mask", type=int)
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    if args.factor_mask is not None:
        if args.budget is None or args.budget < 1:
            parser.error("--factor-mask requires a positive --budget")
        wires, target = two_lit_instance(args.inputs, args.factor_mask)
        width = args.inputs * (args.inputs + 1) // 2
        bank = enumerate_formulas(wires, width, args.max_formula_size, True)
        witness = factor_output(bank, target, width, args.budget, True)
        if witness is None:
            raise SystemExit("The formula catalog found no such factorization")
        gates, out = circuit(witness, target, args.inputs)
        print(f"{len(gates)} gates, output wire {out}")
        for op, a, b in gates:
            print(f"      ⟨GateOp.{op}, [{a}]⟩," if op == "not" else f"      ⟨GateOp.{op}, [{a}, {b}]⟩,")
        return
    board = json.loads(args.board.read_bytes())
    grouped: dict[bool, list[tuple[dict, int, int]]] = defaultdict(list)
    for gap in board["gaps"]:
        if not gap.get("offerable") or gap.get("held") or gap.get("reserved") or gap["kind"] != "prove":
            continue
        if not re.fullmatch(r"L-meta-\d{1,8}", gap["id"]):
            continue
        match = TITLE.fullmatch(gap["title"])
        if match and int(match[1]) == args.inputs:
            grouped[match[3].endswith("/NOT")].append((gap, int(match[2]), int(match[4])))

    inputs, _ = two_lit_instance(args.inputs, 0)
    candidates: list[tuple[int, str, int, int, int]] = []
    for allow_not, tasks in grouped.items():
        expressions = enumerate_formulas(
            inputs, args.inputs * (args.inputs + 1) // 2, args.max_formula_size, allow_not
        )
        for gap, mask, budget in tasks:
            _, target = two_lit_instance(args.inputs, mask)
            if target in expressions:
                gates, _ = circuit(expressions, target, args.inputs)
                if len(gates) <= budget:
                    candidates.append((gap["points"], gap["id"], mask, len(gates), budget))
        print(f"NOT={allow_not}: {len(expressions)} tables from {len(tasks)} eligible board entries")
    for points, unit, mask, gates, budget in sorted(candidates, reverse=True)[:18]:
        print(f"{unit} mask={mask} gates={gates}/{budget} points={points}")


if __name__ == "__main__":
    main()
