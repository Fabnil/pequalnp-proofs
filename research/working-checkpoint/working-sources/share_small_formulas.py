"""Try alternate decompositions of size ten with a shared intermediate gate."""
from functools import cache
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

board_path, output_path=sys.argv[1:]
board=json.loads(Path(board_path).read_bytes())
outside="pequalnp-proofs/lean/PEqualNP/Outside"
lines=subprocess.run(["rg","-n","--no-heading","--glob","L_meta_*.lean",
                      r"HasCircuitSize 5 .*Nat\.testBit",outside],
                     text=True,capture_output=True,check=False).stdout.splitlines()
bound_pattern=re.compile(r'HasCircuitSize 5 \(fun \w+ : Fin 5 → Bool => Nat\.testBit (0x[\da-fA-F]+|\d+) .*?\) \w+\)?:?(?: →)? \s*(\d+) ≤ \w+')
bounds={}
perm_maps=[(order,[sum((x>>i&1)<<q for i,q in enumerate(order)) for x in range(32)]) 
           for order in permutations(range(5))]
for line in lines:
    m=bound_pattern.search(line)
    if not m or int(m[2])<7:
        continue
    path,lineno,_=line.split(":",2)
    val,lb,f=int(m[1],0),int(m[2]),Path(path).stem
    for order,letters in perm_maps:
        table=sum((val>>y&1)<<x for x,y in enumerate(letters))
        current=bounds.get(table)
        if current is None or current[0]<lb or current[0]==lb and f<current[1]:
            bounds[table]=(lb,f,int(lineno),val,order)

def cofactor(table,i,b):
    right=(1<<i)-1
    return sum((table>>((x&right)|(b<<i)|((x>>i)<<(i+1)))&1)<<x for x in range(32))

pattern=re.compile(r"table (\d+) \* 2\^32 \+ (\d+)")
targets={}
for row in board["gaps"]:
    if not row["offerable"] or row["kind"]!="prove" or not row["title"].startswith("Table 2:"):
        continue
    m=pattern.search(row["title"])
    if not m:
        continue
    hi,lo=map(int,m.groups())
    table=(hi<<32)+lo
    candidates=[]
    for i in range(6):
        masks=[cofactor(table,i,b) for b in (0,1)]
        if masks[0]==masks[1]:
            continue
        notes=[bounds.get(m,(0,)) for m in masks]
        u,v=(n[0] for n in notes)
        proven=max(u+1,v+1,min(u,v)+2)
        if proven>=9:
            candidates.append((i,proven,notes))
    if candidates:
        targets[table]=(row["id"],max(c[1] for c in candidates),candidates)
print("Available cards with a matching cofactor bound",len(targets),flush=True)

inputs=[sum(1<<x for x in range(64) if (x>>i)&1) for i in range(6)]
sizes={f:0 for f in inputs}
parents={}
pools=[inputs]
start=monotonic()
for s in range(1,10):
    new=[]
    for k in range((s+1)//2):
        left,right=pools[k],pools[s-1-k]
        candidates=((a,b) for a in left for b in right)
        if k==s-1-k:
            candidates=((a,b) for j,a in enumerate(left) for b in left[:j])
        for a,b in candidates:
            f=a&b
            if f not in sizes:
                sizes[f]=s
                parents[f]=("and",a,b)
                new.append(f)
            f=a|b
            if f not in sizes:
                sizes[f]=s
                parents[f]=("or",a,b)
                new.append(f)
    pools.append(new)

@cache
def support_mask(f):
    return sum(1<<i for i in range(6) if cofactor(f,i,0)!=cofactor(f,i,1))

@cache
def splits(f,s):
    options=[]
    sf=support_mask(f)
    for k in range((s+1)//2):
        for op in ("and","or"):
            if op=="and":
                L=[a for a in pools[k] if a&f==f and support_mask(a)&sf==support_mask(a)]
                R=[b for b in pools[s-1-k] if b&f==f and support_mask(b)&sf==support_mask(b)]
                options.extend((op,a,b) for a in L for b in R if a&b==f and (k*2!=s-1 or a<b))
            else:
                L=[a for a in pools[k] if a|f==f and support_mask(a)&sf==support_mask(a)]
                R=[b for b in pools[s-1-k] if b|f==f and support_mask(b)&sf==support_mask(b)]
                options.extend((op,a,b) for a in L for b in R if a|b==f and (k*2!=s-1 or a<b))
    return tuple(options)

@cache
def routes(f):
    if f in inputs:
        return (frozenset(),)
    found=set()
    for op,left,right in splits(f,sizes[f]):
        for a in routes(left):
            for b in routes(right):
                found.add(a|b|{(f,op,left,right)})
                if len(found)>=30:
                    return tuple(found)
    if found:
        return tuple(found)
    op,left,right=parents[f]
    return (routes(left)[0]|routes(right)[0]|{(f,op,left,right)},)

def realize(f,tree):
    available={v:i for i,v in enumerate(inputs)}
    moves={x:(op,a,b) for x,op,a,b in tree}
    steps=[]
    def add(x):
        if x not in available:
            op,a,b=moves[x]
            a,b=add(a),add(b)
            available[x]=6+len(steps)
            steps.append((op,a,b))
        return available[x]
    output=add(f)
    wires=inputs[:]
    for op,a,b in steps:
        wires.append(wires[a]&wires[b] if op=="and" else wires[a]|wires[b])
    assert wires[output]==f
    return steps,output

found=[]
for f,(unit,bound,proof) in targets.items():
    size=sizes.get(f,10)
    for op,left,right in splits(f,size):
        solved=False
        for a in routes(left):
            for b in routes(right):
                masks={x for x,_,_,_ in a|b}
                if len(masks)+1>bound:
                    continue
                steps,out=realize(f,a|b|{(f,op,left,right)})
                if len(steps)>bound:
                    continue
                assert len(steps)==bound
                found.append({"id":unit,"table":f,"circuit":steps,"output":out,"bound":bound,"cofactorCandidates":proof})
                print("Exact witness candidate",unit,bound,flush=True)
                solved=True
                break
            if solved:
                break
        if solved:
            break
Path(output_path).write_text(json.dumps(found,indent=2)+"\n")
print("Results",len(found),"seconds",round(monotonic()-start,2),flush=True)
