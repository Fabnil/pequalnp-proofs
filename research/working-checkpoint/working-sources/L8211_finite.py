from itertools import combinations
from pathlib import Path
import json
import re


directory = Path(__file__).resolve().parent
source = json.loads((directory / "L8211-prscout.json").read_text())["gaps"][0]["statement"]
table = [
    (int(a), int(b))
    for a, b in re.findall(r"\(\(\s*(\d+)\s*:\s*ℕ\),\s*\(\s*(\d+)\s*:\s*ℕ\)\)", source)
]
assert len(table) == 8
removed = {0, 1, 2, 3, 4, 9, 10, 13, 14}
variables = [i for i in range(26) if i not in removed]
points = [i for i in variables if i < 13]
lines = [i - 13 for i in variables if i >= 13]
differences = {0, 1, 3, 9}
negative = {
    sum(
        1 << k
        for k, v in enumerate(variables)
        if (
            columns[v // 13 if not dual else 1 - v // 13] >>
            ((slope * (v % 13) + shift) * (-1 if dual else 1) % 13)
        ) & 1
    )
    for columns in table for slope in (1, 3, 9) for shift in range(13) for dual in (False, True)
}
edges = {
    (variables.index(p), variables.index(13 + l))
    for p in points for l in lines if (p - l) % 13 in differences
}
positive = {(1 << p) | (1 << l) for p, l in edges}
assert all(n & e != e for e in positive for n in negative)
forbidden = {p for p in combinations(range(len(variables)), 2)
             if any(x & ((1 << p[0]) | (1 << p[1])) == ((1 << p[0]) | (1 << p[1])) for x in negative)}
optional = set(combinations(range(len(variables)), 2)) - forbidden - edges
if __name__ == "__main__":
    maximal = {x for x in negative if not any(x != y and x & y == x for y in negative)}
    print("variables", variables, "edges", len(edges), "negative", len(negative), "maximal", len(maximal))
    print("allowed extra pairs", sorted((variables[a], variables[b]) for a, b in optional))
    for p in points:
        print(p, [l for l in lines if (p - l) % 13 in differences])
