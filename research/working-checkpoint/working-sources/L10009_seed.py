from itertools import combinations
import json
from pathlib import Path
import re


workspace = Path(__file__).resolve().parent
statement = json.loads((workspace / "L10009-live-row.json").read_text())["gaps"][0]["statement"]
ones = json.loads(re.search(r"\[[0-9, ]+\]", statement).group())
full = (1 << len(ones)) - 1
zeros = [full ^ row for row in ones]
labels = list(combinations(range(4), 2))
rectangles = []
for line in range(len(ones)):
    if not (ones[0] >> line) & 1:
        continue
    points = [point for point, row in enumerate(ones) if (row >> line) & 1]
    assert len(points) == len(labels)
    for label in range(4):
        selected = [point for point, pair in zip(points, labels) if label in pair]
        rows = sum(1 << point for point in selected)
        cols = full
        for point in selected:
            cols &= zeros[point]
        rectangles.append((rows, cols))

covered = [0] * len(ones)
for rows, cols in rectangles:
    for point in range(len(ones)):
        if rows & (1 << point):
            covered[point] |= cols
assert covered == zeros
data = [f"{len(ones)} {len(ones)}", " ".join(map(str, ones)), str(len(rectangles))]
data.extend(f"{rows} {cols}" for rows, cols in rectangles)
(workspace / "L10009-seed.txt").write_text("\n".join(data) + "\n")
