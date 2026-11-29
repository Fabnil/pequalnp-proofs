"""Find the requested six-input functions among small monotone formulas."""
import json
from pathlib import Path
import re
import sys
from time import monotonic

board_file, data_file, max_size = sys.argv[1:]
depth_limit = int(max_size)
board = json.loads(Path(board_file).read_bytes())
table_pattern = re.compile(r"table (\d+) \* 2\^32 \+ (\d+)")
targets = {}
for row in board["gaps"]:
    if not row["offerable"] or row["kind"] != "prove" or not row["title"].startswith("Table 2:"):
        continue
    pattern = table_pattern.search(row["title"])
    if pattern:
        high, low = map(int,pattern.groups())
        targets[(high << 32) + low] = row["id"]

inputs = [sum(1 << mask for mask in range(64) if (mask >> i) & 1) for i in range(6)]
sizes = {mask: 0 for mask in inputs}
pools = [inputs]
parents = {}
start = monotonic()
last_targets = set(targets)
for size in range(1,depth_limit + 1):
    new = []
    for d in range((size + 1) // 2):
        a, b = pools[d], pools[size-1-d]
        matches = (
            ((left,right) for i,left in enumerate(a) for right in a[:i])
            if d == size - 1 - d else
            ((left,right) for left in a for right in b)
        )
        for left,right in matches:
            conjunction,disjunction = left & right,left | right
            if size==depth_limit:
                # Last-layer functions are never needed as subexpressions.
                for operation,mask in (("and",conjunction),("or",disjunction)):
                    if mask in last_targets:
                        sizes[mask]=size
                        parents[mask]=(operation,left,right)
                        last_targets.remove(mask)
                        new.append(mask)
            else:
                if conjunction not in sizes:
                    sizes[conjunction]=size
                    parents[conjunction]=("and",left,right)
                    new.append(conjunction)
                if disjunction not in sizes:
                    sizes[disjunction]=size
                    parents[disjunction]=("or",left,right)
                    new.append(disjunction)
    pools.append(new)
    last_targets.difference_update(new)
    print(size, len(new),"targets",sum(x in targets for x in new),flush=True)

def witness(value):
    seen={mask:i for i,mask in enumerate(inputs)}
    gates=[]
    def build(mask):
        if mask not in seen:
            op,left,right=parents[mask]
            a,b=build(left),build(right)
            seen[mask]=len(gates)+len(inputs)
            gates.append((op,a,b))
        return seen[mask]
    output=build(value)
    wires=inputs[:]
    for op,a,b in gates:
        wires.append(wires[a]&wires[b] if op=="and" else wires[a]|wires[b])
    assert wires[output]==value
    return gates,output

found=[]
for mask,identifier in targets.items():
    if mask in sizes:
        gates,output=witness(mask)
        found.append({"id":identifier,"table":mask,"formula_size":sizes[mask],"circuit":gates,"output":output})
found.sort(key=lambda r:(len(r["circuit"]),r["id"]))
Path(data_file).write_text(json.dumps(found,indent=2)+"\n")
print("results",[(r["id"],len(r["circuit"])) for r in found],"seconds",round(monotonic()-start,2),flush=True)
