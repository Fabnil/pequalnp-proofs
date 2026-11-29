from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys
import time

from pair25014 import extract
from synthesize25014 import bits, weight, TARGET, circuit_value

def search(path):
    code, _ = json.loads(path.read_text())
    factors = extract(code)
    desired = sorted({w for _,a,b in factors for w in (a,b) if w & (w-1)})
    universe = set()
    for mask in desired:
        p=mask
        while p:
            if p & (p-1):
                universe.add(p)
            p=(p-1)&mask
    universe = sorted(universe, key=lambda a:(weight(a),a))
    ids={m:1<<i for i,m in enumerate(universe)}
    cap=26-(2*len(factors)-1)
    wanted=sum(ids[g] for g in desired)
    counter=0
    abort=time.monotonic()+10
    visited=set()
    print("desired OR supports",len(desired),"auxiliary budget",cap-len(desired),"candidate support universe",len(universe),flush=True)

    @lru_cache(None)
    def plans(mask):
        pairs={}
        a=(mask-1)&mask
        while a:
            need=mask^a
            x=a
            while True:
                b=need|x
                if a<=b<mask:
                    ids_ab=ids.get(a,0)|ids.get(b,0)
                    if ids_ab not in pairs:
                        pairs[ids_ab]=(a,b)
                if not x:break
                x=(x-1)&a
            a=(a-1)&mask
        return pairs

    def go(select,used):
        nonlocal counter
        if select in visited:return None
        counter+=1
        if counter%64==0 and time.monotonic()>abort:
            raise TimeoutError
        visited.add(select)
        branch=None
        for i in bits(select):
            plan=plans(universe[i])
            missing={p&~select for p in plan}
            if 0 in missing:continue
            if used==cap:return None
            singles={x for x in missing if not x&(x-1)}
            if used+1==cap:
                options=singles
            else:
                blocked=0
                for h in singles:blocked|=h
                options=singles|{x for x in missing if not x&blocked}
            if not options:return None
            if branch is None or len(options)<len(branch):
                branch=options
        if branch is None:
            return select
        for extra in sorted(branch,key=lambda a:(weight(a),-a)):
            good=go(select|extra, used+weight(extra))
            if good is not None:
                return good
        return None

    try:
        answer=go(wanted,len(desired))
    except TimeoutError:
        print("bounded cutoff",counter,"states")
        return
    if answer is None:
        print("no ≤26 for this exact choice of five factors",counter,"states")
        return
    gates=[]
    known={1<<i:i for i in range(16)}
    for i in bits(answer):
        mask=universe[i]
        a,b=next(p for k,p in plans(mask).items() if k&answer==k)
        known[mask]=16+len(gates)
        gates.append(("or",known[a],known[b]))
    final=[]
    for _,a,b in factors:
        final.append(16+len(gates))
        gates.append(("and",known[a],known[b]))
    out=final[0]
    for p in final[1:]:
        gates.append(("or",out,p))
        out=15+len(gates)
    assert len(gates)<=26
    assert circuit_value(gates,out)==TARGET
    path.write_text(json.dumps([gates,out]))
    print("improved",len(gates),"after",counter,"states")

if __name__=="__main__":
    search(Path(sys.argv[1]))
