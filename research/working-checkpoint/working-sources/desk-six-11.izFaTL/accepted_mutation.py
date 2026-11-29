from itertools import permutations
from pathlib import Path
import json
import subprocess
import sys

from graft_six_input_gate import evaluate
from mutate_six_input_witness import live_circuit
from short_six_input_targets import INPUTS

base = Path(sys.argv[1])
targets = json.loads((base/"plans.json").read_text())
old = json.load(open(".pnp-local/runs/accepted-six-input-witnesses.json"))
donors = [
    row for row in old
    if len(row["circuit"])<=16 and row["output"]<6+len(row["circuit"])
    and all(op in {"and","or"} and 0<=a<i+6 and 0<=b<i+6
            for i,(op,a,b) in enumerate(row["circuit"]))
]
data = [f"{len(targets)} {len(donors)}"]
data.extend(f"{r['table']} 13" for r in targets)
for row in donors:
    data.append(f"{len(row['circuit'])} {row['output']}")
    data.extend(f"{int(op=='or')} {a} {b}" for op,a,b in row["circuit"])
try:
    r=subprocess.run([".pnp-local/tmp/mutate_six_input_circuits"],
                     input="\n".join(data)+"\n",capture_output=True,text=True,
                     timeout=20,check=False)
except subprocess.TimeoutExpired:
    print("mutation bounded timeout",flush=True)
    sys.exit(0)
if r.returncode:
    raise RuntimeError((r.returncode,r.stderr))
p = list(permutations(range(6)))
hits=[]
for line in r.stdout.splitlines():
    row, donor, gate, is_or, a, b, perm, flip, size = map(int,line.split())
    source=donors[donor]
    circuit=[tuple(g) for g in source["circuit"]]
    circuit[gate] = ("or" if is_or else "and",a,b)
    output=source["output"]
    circuit,output=live_circuit(circuit,output)
    inverse={x:i for i,x in enumerate(p[perm])}
    remap=lambda x:inverse.get(x,x)
    circuit=[(op if not flip else ("and" if op=="or" else "or"),remap(a),remap(b))
             for op,a,b in circuit]
    output=remap(output)
    assert size==len(circuit)
    assert evaluate(circuit,output,INPUTS)==targets[row]["table"]
    hit=dict(targets[row],circuit=circuit,output=output,donor=source["donor"])
    hits.append(hit)
    print(hit["id"],"size",size,"from",source["donor"],flush=True)
(base/"mutation-upper-13.json").write_text(json.dumps(hits,indent=2)+"\n")
print("checked donors",len(donors),"hits",len(hits),flush=True)
