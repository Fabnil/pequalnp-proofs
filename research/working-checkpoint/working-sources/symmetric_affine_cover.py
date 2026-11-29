"""Search for a zero rectangle cover invariant under a specified affine action."""
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(".pnp-local/tmp")
MASKS=json.loads((ROOT/"matrix-10025.json").read_text())
N,M=25,30

def compose(p,q):
    return [p[q[i]] for i in range(len(p))]

def orbit_permutations(mode):
    def linear(x,y):
        return ((-y)%5,(x-y)%5) if mode==3 else ((-x)%5,(-y)%5)
    row=[5*u+v for p in range(N) for u,v in [linear(*divmod(p,5))]]
    columns={sum(1<<p for p,v in enumerate(MASKS) if v>>l&1):l for l in range(M)}
    col=[columns[sum(1<<row[p] for p,v in enumerate(MASKS) if v>>l&1)] for l in range(M)]
    rp,cp=[list(range(N))],[list(range(M))]
    for _ in range(1,mode):
        rp.append(compose(row,rp[-1]))
        cp.append(compose(col,cp[-1]))
    assert compose(row,rp[-1])==rp[0] and compose(col,cp[-1])==cp[0]
    assert all(MASKS[p]>>l&1==MASKS[row[p]]>>col[l]&1 for p in range(N) for l in range(M))
    return rp,cp

def solve(mode,seconds):
    rp,cp=orbit_permutations(mode)
    floating,fixed=(5,0) if mode==3 else (7,1)
    count=floating+fixed
    rows=[[f"p{i}_{p}" for p in range(N)] for i in range(count)]
    cols=[[f"l{i}_{l}" for l in range(M)] for i in range(count)]
    names=[v for sets_ in [rows,cols] for vs in sets_ for v in vs]
    def join(op,items):
        return f"({op} {' '.join(items)})"
    def present(xs):
        return join("or",xs)
    def bitcode(xs):
        bits=[f"(ite {x} #b1 #b0)" for x in reversed(xs)]
        return join("concat",bits)
    formula=["(set-logic QF_BV)",f"(set-option :timeout {1000*seconds})","(set-option :sat.random_seed 173)"]
    formula.extend(f"(declare-fun {v} () Bool)" for v in names)
    def assume(x):
        formula.append(f"(assert {x})")
    for i,(a,b) in enumerate(zip(rows,cols)):
        assume(present(a))
        assume(present(b))
        for p,v in enumerate(a):
            assume(f"(= {v} {join('and', [f'(not {b[l]})' for l in range(M) if MASKS[p] >> l & 1])})")
        for l,v in enumerate(b):
            assume(f"(= {v} {join('and', [f'(not {a[p]})' for p in range(N) if MASKS[p] >> l & 1])})")
        if i<floating:
            code=bitcode(a)
            for permutation in rp[1:]:
                assume(f"(bvule {code} {bitcode([a[j] for j in permutation])})")
            if i>0:
                assume(f"(bvule {bitcode(rows[i-1])} {code})")
        else:
            for p in range(N):
                assume(f"(= {a[p]} {a[rp[1][p]]})")
            for l in range(M):
                assume(f"(= {b[l]} {b[cp[1][l]]})")
    zeros={(p,l) for p in range(N) for l in range(M) if not MASKS[p]>>l&1}
    representatives={min((x[p],y[l]) for x,y in zip(rp,cp)) for p,l in zeros}
    for p,l in sorted(representatives):
        witness=[]
        for i in range(floating):
            witness.extend(f"(and {rows[i][x[p]]} {cols[i][y[l]]})" for x,y in zip(rp,cp))
        witness.extend(f"(and {rows[i][p]} {cols[i][l]})" for i in range(floating,count))
        assume(present(witness))
    formula+=["(check-sat)",f"(get-value ({' '.join(names)}))"]
    command=["/opt/homebrew/bin/z3","-in","-memory:1000"]
    act=subprocess.run(command,input="\n".join(formula),text=True,capture_output=True,timeout=seconds+8)
    state=act.stdout.splitlines()[0] if act.stdout else act.stderr[:160]
    print("Order",mode,"cell orbits",len(representatives),"result",state,flush=True)
    if state!="sat":
        return
    yes=set(re.findall(r"\(([pl][0-9]+_[0-9]+) true\)",act.stdout))
    boxes=set()
    for i in range(count):
        selected_rows=[p for p,s in enumerate(rows[i]) if s in yes]
        selected_cols=[l for l,s in enumerate(cols[i]) if s in yes]
        for x,y in zip(rp,cp) if i<floating else [(rp[0],cp[0])]:
            boxes.add((sum(1<<x[p] for p in selected_rows),sum(1<<y[l] for l in selected_cols)))
    target={(p,l) for a,b in boxes for p in range(N) if a>>p&1 for l in range(M) if b>>l&1}
    assert target==zeros and len(boxes)<=15
    (ROOT/f"affine-cover-order-{mode}-witness.json").write_text(json.dumps(sorted(boxes))+"\n")
    print("Exact witness with",len(boxes),"rectangles",flush=True)
    
if __name__=="__main__":
    solve(int(sys.argv[1]),int(sys.argv[2]))
