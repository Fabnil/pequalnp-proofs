import json
from pathlib import Path
import re
import subprocess


directory = Path(__file__).resolve().parent
rows = list(map(int, (directory / "L10009-seed.txt").read_text().splitlines()[1].split()))
size, budget = len(rows), 19
seed_paths = [
    directory / name
    for name in (
        "L10009-cover-multiplier4.json.near", "L10009-cover-elation.json.near",
        "L10009-cover19.json.near",
    )
]


def missing(masks):
    count = 0
    full = (1 << size) - 1
    for point, ones in enumerate(rows):
        union = 0
        for row, col in masks:
            if row & (1 << point):
                assert not (ones & col)
                union |= col
        count += bin((full ^ ones) & ~union).count("1")
    return count


seeds = [
    sorted([tuple(map(int, row.split())) for row in path.read_text().splitlines()], reverse=True)
    for path in seed_paths if path.exists()
]
masks = min(seeds, key=missing)
assert len(masks) == budget
print("Starting from", missing(masks), "uncovered cells", flush=True)
smt = ["(set-option :timeout 68000)", "(set-option :sat.phase always_false)"]
variables = [
    (f"v{side}_{rectangle}_{index}", bool(masks[rectangle][side] & (1 << index)))
    for side in range(2) for rectangle in range(budget) for index in range(size)
]
smt.extend(f"(declare-const {name} Bool)" for name, _ in variables)


def literal(side, rectangle, index, positive=True):
    variable = f"v{side}_{rectangle}_{index}"
    previously = bool(masks[rectangle][side] & (1 << index))
    return variable if positive != previously else f"(not {variable})"


for i, ones in enumerate(rows):
    for j in range(size):
        if (ones >> j) & 1:
            smt.extend(
                f"(assert (or {literal(0,r,i,False)} {literal(1,r,j,False)}))"
                for r in range(budget)
            )
        else:
            choices = " ".join(
                f"(and {literal(0,r,i)} {literal(1,r,j)})" for r in range(budget)
            )
            smt.append(f"(assert (or {choices}))")

for r in range(budget):
    flags = " ".join(f"(ite {literal(0,r,i)} #b1 #b0)" for i in reversed(range(size)))
    smt.append(f"(define-fun row{r} () (_ BitVec {size}) (concat {flags}))")
for r in range(budget - 1):
    smt.append(f"(assert (bvuge row{r} row{r + 1}))")
smt.extend(["(check-sat-using (then simplify bit-blast sat))", "(get-info :reason-unknown)"])
smt.append(f"(get-value ({' '.join(name for name, _ in variables)}))")
(directory / "L10009-full.smt2").write_text("\n".join(smt) + "\n")
result = subprocess.run(
    ["/opt/homebrew/bin/z3", "-memory:512", str(directory / "L10009-full.smt2")],
    capture_output=True, text=True, timeout=75,
)
status = result.stdout.splitlines()
print("\n".join(status[:2]), flush=True)
if not status or status[0] != "sat":
    if result.stderr:
        print(result.stderr[:350])
    raise SystemExit(1)
values = dict(re.findall(r"\((v[01]_\d+_\d+) (true|false)\)", result.stdout))
new_boxes = [[0, 0] for _ in range(budget)]
for name, previously in variables:
    if (values[name] == "true") != previously:
        side, rectangle, index = map(int, name[1:].split("_"))
        new_boxes[rectangle][side] |= 1 << index
assert missing(new_boxes) == 0
(directory / "L10009-cover-sat.json").write_text(json.dumps(new_boxes) + "\n")
