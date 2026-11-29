from itertools import combinations
from pathlib import Path
import json
import random
import sys
import time

import rewrite25014 as rw
from graft_six_input_gate import evaluate
from short_six_input_targets import INPUTS

rw.SOURCE=list(INPUTS)
rw.BASE=6
rng=random.Random(26011)

def search(row):
    code=tuple(tuple(g) for g in row["circuit"])
    initial=(code,row["output"])
    best=initial
    visited=set()
    queue=[initial]
    deadline=time.monotonic()+3.0
    while queue and time.monotonic()<deadline:
        code,out=queue.pop(rng.randrange(len(queue)))
        if (code,out) in visited: continue
        visited.add((code,out))
        val=rw.run(code)
        assert val[out]==row["table"]
        deps=[0]*6
        for _,a,b in code:
            deps.append((1<<a)|(1<<b)|deps[a]|deps[b])
        for target in range(6,6+len(code)):
            care=rw.run(code,target)[out]^val[out]
            req=val[target]&care
            src=[(v,h) for v,h in enumerate(val)
                 if v!=target and not (deps[v]>>target&1)]
            candidates=[v for v,h in src if h&care==req]
            for (a,p),(b,q) in combinations(src,2):
                if (p|q)&care==req:
                    candidates.append(("or",a,b))
                if (p&q)&care==req:
                    candidates.append(("and",a,b))
            rng.shuffle(candidates)
            for replacement in candidates:
                modified=rw.rebuild(code,out,target,replacement)
                if len(modified[0])<len(best[0]):
                    best=modified
                    assert evaluate(*best, INPUTS)==row["table"]
                    print(row["id"],"improved",len(best[0]),"seen",len(visited),flush=True)
                    if len(best[0])<=12:
                        return best
                    queue=[best]
                if modified not in visited and len(modified[0])==len(best[0]) and len(queue)<500:
                    queue.append(modified)
    print(row["id"],"best",len(best[0]),"states",len(visited),flush=True)
    return best

d=Path(sys.argv[1])
hits=[]
for row in json.loads((d/"partition-witnesses.json").read_text()):
    if len(row["circuit"])>14:
        continue
    v,o=search(row)
    if len(v)<=13:
        hits.append(dict(row,circuit=v,output=o))
(d/"rewired-upper-13.json").write_text(json.dumps(hits,indent=2)+"\n")
