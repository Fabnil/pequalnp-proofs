from itertools import permutations
from pathlib import Path


workspace = Path(__file__).resolve().parent
source = (workspace / "L10009-seed.txt").read_text().splitlines()
rows = list(map(int, source[1].split()))
infinite = [i for i, row in enumerate(rows) if row & 1]
horizontal = [j for j in range(1, 31) if rows[infinite[0]] & (1 << j)]
vertical = [j for j in range(1, 31) if rows[infinite[1]] & (1 << j)]
grid = [
    [next(i for i, row in enumerate(rows) if row & (1 << h) and row & (1 << v)) for v in vertical]
    for h in horizontal
]
columns = [frozenset(i for i, row in enumerate(rows) if row & (1 << j)) for j in range(31)]
line_numbers = {col: j for j, col in enumerate(columns)}
for remaining in permutations(range(1, 5)):
    cycle = (0,) + remaining
    points = list(range(31))
    for horizontal_row in grid:
        for current, nxt in zip(cycle, cycle[1:] + cycle[:1]):
            points[horizontal_row[current]] = horizontal_row[nxt]
    images = [frozenset(points[i] for i in col) for col in columns]
    if not all(image in line_numbers for image in images):
        continue
    lines = [line_numbers[image] for image in images]
    target = workspace / "L10009-elation.txt"
    target.write_text("5\n" + " ".join(map(str, points)) + "\n" + " ".join(map(str, lines)) + "\n")
    break
else:
    raise SystemExit("No horizontal elation in the exact plane")
