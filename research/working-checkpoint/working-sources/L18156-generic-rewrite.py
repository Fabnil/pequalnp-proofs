"""One bounded circuit rewrite search on the generic incidence promise."""
from collections import Counter
import json
from pathlib import Path
import random
import sys
import time

scratch = Path(__file__).resolve().parent
sys.path.insert(0, str(scratch / "short-desk-lean-memory"))
import try_18541 as table
import try_18541_windows as rewrite

data = json.loads((scratch / "L18156-generic-table.json").read_text())
edges = [(p, 13 + line) for p, line in data["edges"]]
positives = [(1 << p) | (1 << line) for p, line in edges]
rows = positives + data["generic"]
table.BASE = [sum(1 << i for i, bits in enumerate(rows) if bits >> wire & 1)
              for wire in range(26)]
table.POS = [(1 << len(positives)) - 1]
table.NEG = [((1 << len(rows)) - 1) ^ table.POS[0]]
table.FULL = (1 << len(rows)) - 1
rewrite.POS, rewrite.NEG, rewrite.FULL = table.POS, table.NEG, table.FULL


def witness(rng, line_star_fraction):
    gates = []
    centers = {}
    for point, line in edges:
        center, leaf = (line, point) if rng.random() < line_star_fraction else (point, line)
        centers.setdefault(center, []).append(leaf)

    def gate(op, a, b):
        gates.append((op, min(a, b), max(a, b)))
        return 25 + len(gates)

    def union(wires):
        queue = list(wires)
        rng.shuffle(queue)
        while len(queue) > 1:
            queue.append(gate(1, queue.pop(), queue.pop()))
        return queue[0]

    return gates, [union(gate(0, center, union(xs)) for center, xs in centers.items())]


start = time.process_time()
deadline = time.monotonic() + 44
def expired():
    return time.process_time() - start >= 40 or time.monotonic() >= deadline


rng = random.Random(18156)
best = witness(rng, 0)
assert table.is_witness(*best)
visited = set()
counts = Counter()
while len(best[0]) > 63 and not expired():
    current = witness(rng, rng.choice((0, 0, 1, 0.12, 0.3, 0.72)))
    for _ in range(8):
        visited.add(rewrite.shape(*current))
        candidate = rewrite.probe(*current, visited, rng, expired, counts)
        if candidate is None:
            break
        current = candidate
        if len(current[0]) < len(best[0]):
            best = current
            if len(best[0]) <= 63:
                break

assert table.is_witness(*best)
result = dict(gates=best[0], outputs=best[1], counts=dict(counts))
(scratch / "L18156-generic-best.json").write_text(json.dumps(result))
print(len(best[0]), dict(counts), f"{time.process_time() - start:.2f} CPU seconds")
