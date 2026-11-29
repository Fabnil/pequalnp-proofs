from itertools import combinations
from pathlib import Path
import json
import sys
import time

from synthesize25014 import SOURCE, TARGET, circuit_value, rng

BASE = len(SOURCE)
FULL = (1 << 64) - 1

def run(code, flip=None):
    values = SOURCE.copy()
    for i, (op,a,b) in enumerate(code,BASE):
        x = values[a]&values[b] if op=="and" else values[a]|values[b]
        values.append(x if i != flip else x ^ FULL)
    return values

def rebuild(code, out, wire, donor):
    new=[]
    assign={i:i for i in range(BASE)}
    def visit(i):
        if i in assign:
            return assign[i]
        if i == wire and isinstance(donor,int):
            return visit(donor)
        op,a,b = donor if i == wire else code[i-BASE]
        a,b = sorted((visit(a),visit(b)))
        assign[i] = BASE+len(new)
        new.append((op,a,b))
        return assign[i]
    result=visit(out)
    return tuple(new),result

def search(where):
    path=Path(where)
    starting,out=json.loads(path.read_text())
    start=tuple(tuple(g) for g in starting)
    assert circuit_value(start,out)==TARGET
    seen=set()
    initial=(start,out)
    frontier=[initial]
    deadline=time.monotonic()+12
    moves=0
    while frontier and time.monotonic()<deadline:
        code,out=frontier.pop(rng.randrange(len(frontier)))
        if (code,out) in seen:
            continue
        seen.add((code,out))
        val=run(code)
        deps=[0]*BASE
        for _,a,b in code:
            deps.append((1<<a)|(1<<b)|deps[a]|deps[b])
        allowed=npairs=0
        next_states=[]
        for target in range(BASE,BASE+len(code)):
            care=run(code,target)[out]^val[out]
            need=val[target]&care
            banned=care&~need
            src=[(i,x) for i,x in enumerate(val) if i!=target and not (deps[i]>>target&1)]
            out_alts=[i for i,x in src if (need&x)==need and not (banned&x)]
            for (i,x),(j,y) in combinations(src,2):
                if (x&y)&care==need:
                    out_alts.append(("and",i,j))
                if (x|y)&care==need:
                    out_alts.append(("or",i,j))
            rng.shuffle(out_alts)
            for alternative in out_alts:
                new,new_o=rebuild(code,out,target,alternative)
                if len(new)<len(start):
                    print("improved",len(new),"states",len(seen),flush=True)
                    assert circuit_value(new,new_o)==TARGET
                    path.write_text(json.dumps([new,new_o]))
                    if len(new)<=26:
                        return
                if (new,new_o) not in seen and len(new)==len(start):
                    next_states.append((new,new_o))
                moves+=1
        frontier+=rng.sample(next_states,min(50,len(next_states)))
        if len(frontier)>500:
            frontier=rng.sample(frontier,500)
    print("rewritten states",len(seen),"moves",moves,"no smaller circuit",flush=True)

if __name__=="__main__":
    search(sys.argv[1])
