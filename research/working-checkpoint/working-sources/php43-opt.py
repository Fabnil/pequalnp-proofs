"""Search a pool of ordinary resolution steps for a 55-line refutation."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import re
import subprocess


root = Path(__file__).parent
axioms = [7 << (3 * p) for p in range(4)]
axioms.extend((1 << (12 + 3 * p + h)) | (1 << (12 + 3 * q + h))
              for h in range(3) for p, q in combinations(range(4), 2))
pool = defaultdict(list)
for row in (root / "php43-pool.txt").read_text().splitlines():
    clause, positive, negative, pivot = map(int, row.split())
    if clause == 0 and pivot != 0:
        continue
    if bin(clause).count("1") <= 4:
        pool[clause].append((positive, negative, pivot))

available = set(axioms)
while True:
    following = available | {c for c, options in pool.items()
                             if any(p in available and q in available for p, q, _ in options)}
    if available == following:
        break
    available = following

clauses = sorted((pool.keys() & available) - set(axioms))
valid = {c: [(p, q, v) for p, q, v in pool[c] if p in available and q in available]
         for c in clauses}
is_axiom = set(axioms).__contains__
lines = ["(set-logic ALL)", "(set-option :timeout 85000)"]
for c in clauses:
    lines.extend((f"(declare-const c{c} Bool)", f"(declare-const t{c} (_ BitVec 6))"))
    lines.append(f"(assert (=> c{c} (bvult t{c} (_ bv34 6))))")
for c, options in valid.items():
    supports = []
    for p, q, _ in options:
        parents = [f"c{v} (bvult t{v} t{c})" for v in (p, q) if not is_axiom(v)]
        supports.append(f"(and {' '.join(parents)})" if parents else "true")
    lines.append(f"(assert (=> c{c} (or {' '.join(supports)})))")
lines.extend(("(assert c0)", f"(assert ((_ at-most 33) {' '.join(f'c{c}' for c in clauses)}))",
              "(check-sat)", f"(get-value ({' '.join(f'c{c} t{c}' for c in clauses)}))"))
print(len(clauses), sum(map(len, valid.values())), flush=True)
result = subprocess.run(["/opt/homebrew/bin/z3", "-in", "-memory:700"], input="\n".join(lines),
                        capture_output=True, text=True, timeout=95)
answer = result.stdout.splitlines()[0]
print(answer, flush=True)
if answer != "sat":
    if answer != "unknown":
        print(result.stderr[:400], result.stdout[:400])
    raise SystemExit(1)
used = set(map(int, re.findall(r"\(c(\d+) true\)", result.stdout)))
order = {int(c): int(t[2:], 16 if t.startswith("#x") else 2)
         for c, t in re.findall(r"\(t(\d+) (#x[\da-f]+|#b[01]+)\)", result.stdout)}
position = {c: i for i, c in enumerate(axioms)}
trace = [(c, -1, -1, 0) for c in axioms]
for c in sorted(used, key=order.__getitem__):
    p, q, pivot = next((p, q, v) for p, q, v in valid[c] if p in position and q in position)
    position[c] = len(trace)
    trace.append((c, position[p], position[q], pivot))
(root / "php43-proof.txt").write_text("\n".join(" ".join(map(str, step)) for step in trace) + "\n")
print("Lines", len(trace))
