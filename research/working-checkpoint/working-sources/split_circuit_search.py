"""Split the first step of the two-extra-wire check into Lean declarations."""

from itertools import combinations
from pathlib import Path
import sys


def split_search(n, table, wires_name, name):
    """Return a proof excluding n+1 gates without one giant kernel reduction."""
    full = f"(2 ^ (2 ^ {n}) - 1)"
    wires = [sum(1 << x for x in range(1 << n) if x >> j & 1) for j in range(n)]
    body = []
    pair_names, one_names, zero_names = [], [], []

    def nums(values):
        return "[" + ", ".join(map(str, values)) + "]"

    def initial_branch(value, remaining, extra):
        return (
            f"sE {full} {table} {n} {extra} "
            f"(({value}) :: {wires_name}) (({value}) :: {remaining})"
        )

    def either(left, right, remaining, extra):
        return " ||\n    ".join([
            initial_branch(f"{left} &&& {right}", remaining, extra),
            initial_branch(f"{left} ||| {right}", remaining, extra),
        ])

    def add(label, expression):
        body.append(
            "set_option maxRecDepth 40000 in\n"
            "set_option maxHeartbeats 0 in\n"
            f"theorem {label} : ({expression}) = false := by decide +kernel\n"
        )

    pairs = []
    for j, k in combinations(range(n), 2):
        left, right = wires[j], wires[k]
        remaining = nums(w for i, w in enumerate(wires) if i not in (j, k))
        pairs.append(f"({left}, {right}, {remaining})")
        label = f"{name}Pair{j}_{k}"
        add(label, either(str(left), str(right), remaining, 2))
        pair_names.append(label)

    singles = []
    for j, left in enumerate(wires):
        remaining = nums(w for i, w in enumerate(wires) if i != j)
        singles.append(f"({left}, {remaining})")
        label = f"{name}One{j}"
        add(label, f"((0 :: {wires_name}).any fun w => {either(str(left), 'w', remaining, 1)})"
            f" ||\n    {initial_branch(f'{full} ^^^ {left}', remaining, 1)}")
        one_names.append(label)

    for j, left in enumerate([0, *wires]):
        label = f"{name}Zero{j}"
        second_operand = "w'"
        add(label, f"((0 :: {wires_name}).any fun w' => {either(str(left), second_operand, wires_name, 0)})"
            f" ||\n    {initial_branch(f'{full} ^^^ {left}', wires_name, 0)}")
        zero_names.append(label)

    def simp_names(labels):
        return ", ".join(labels)

    body.append(f"""
theorem {name}Pairs : prs2 {wires_name} = [{', '.join(pairs)}] := by decide +kernel

theorem {name}Picks : picks {wires_name} = [{', '.join(singles)}] := by decide +kernel

theorem {name}Options : (0 :: {wires_name}) = {nums([0, *wires])} := rfl

set_option maxRecDepth 12000 in
theorem {name} : sE {full} {table} {n+1} 2 {wires_name} {wires_name} = false := by
  rw [sE]
  have pairBranches : (prs2 {wires_name}).any (fun q =>
      {either('q.1', 'q.2.1', 'q.2.2', 2)}) = false := by
    rw [{name}Pairs]
    simp only [List.any_cons, List.any_nil, {simp_names(pair_names)}, Bool.false_or]
  have oneBranches : (picks {wires_name}).any (fun q =>
      ((0 :: {wires_name}).any fun w => {either('q.1', 'w', 'q.2', 1)})
        || {initial_branch(f'{full} ^^^ q.1', 'q.2', 1)}) = false := by
    rw [{name}Picks]
    simp only [List.any_cons, List.any_nil, {simp_names(one_names)}, Bool.false_or]
  have zeroBranches : (0 :: {wires_name}).any (fun w =>
      ((0 :: {wires_name}).any fun w' => {either('w', "w'", wires_name, 0)})
        || {initial_branch(f'{full} ^^^ w', wires_name, 0)}) = false := by
    conv_lhs => arg 1; rw [{name}Options]
    simp only [List.any_cons, List.any_nil, {simp_names(zero_names)}, Bool.false_or]
  simp only [pairBranches, oneBranches, zeroBranches, Bool.false_or, Bool.and_false]
""")
    return "\n".join(body)


if __name__ == "__main__":
    source, destination, n, table, wires_name = sys.argv[1:]
    source, destination = Path(source), Path(destination)
    code = source.read_text()
    block = "set_option maxRecDepth 40000 in\nset_option maxHeartbeats 0 in\ntheorem bound"
    assert code.count(block) == 1
    code = code.replace(block, split_search(int(n), int(table), wires_name, "rejectTwoExtras") + "\n" + block)
    target = "  interval_cases e <;> decide +kernel\n"
    assert code.count(target) == 1
    code = code.replace(target, "  interval_cases e\n  · decide +kernel\n  · decide +kernel\n  · exact rejectTwoExtras\n")
    destination.write_text(code)
