"""Check the finite combinatorial input of the rare-moment construction."""

import json
from pathlib import Path

data = json.loads(Path(__file__).with_name("rare-moment-selectors.json").read_text())
width, weight, labels = data["positions"], data["weight"], data["labels"]
assert (width, weight, len(labels)) == (22, 7, 32815)
assert len(labels) > 2 ** (width - weight)
assert all(isinstance(x, int) and 0 <= x < 2**width and bin(x).count("1") == weight for x in labels)
selected = set(labels)
assert len(selected) == len(labels)
for left, right in zip(labels, labels[1:]):
    union = left | right
    assert bin(union).count("1") == weight + 1
    contained = {
        union ^ (1 << bit)
        for bit in range(width)
        if union & (1 << bit) and (union ^ (1 << bit)) in selected
    }
    assert contained == {left, right}
print(f"Verified {len(labels)} labels of weight {weight} on {width} bits.")
