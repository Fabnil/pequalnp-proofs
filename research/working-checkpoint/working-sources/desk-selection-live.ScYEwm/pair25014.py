from itertools import combinations
from pathlib import Path
import json
import sys
import time

import synthesize25014 as s

def extract(code):
    support = [1 << i for i in range(16)]
    factors = []
    for op, a, b in code:
        if op == "and":
            factors.append(s.pair(support[a], support[b]))
            support.append(0)
        else:
            support.append(support[a] | support[b])
    return factors

def run(where):
    path = Path(where)
    code, out = json.loads(path.read_text())
    orig = extract(code)
    assert s.coverage(orig) == s.TARGET
    best=code,out,orig
    pool=s.generate_factors()
    size={vm:s.weight(vm) for f in pool for vm in f}
    ix = list(combinations(range(len(orig)),2))
    bound = time.monotonic() + 12
    trials = 0
    current = orig
    visited=set()
    while time.monotonic()<bound:
        s.rng.shuffle(ix)
        choices=[]
        skipped=0
        for i,j in ix:
            front=[f for k,f in enumerate(current) if k not in (i,j)]
            key=tuple(sorted(front))
            if key in visited:
                skipped+=1
                continue
            visited.add(key)
            want=s.TARGET & ~s.coverage(front)
            terms=[x for _,a,b in front for x in (a,b)]
            def cost(f):
                v,a,b=f
                return size[a]+size[b]-0.85*sum(max(s.weight(w&x) for w in terms) for x in (a,b))
            pool2=sorted((p for p in pool if p[0]&want),key=cost)
            locations={x:0 for x in s.bits(want)}
            for k,(mask,_,_) in enumerate(pool2):
                for bit in s.bits(mask&want):
                    locations[bit] |= 1<<k
            first_choices=sorted(pool2,key=lambda f: cost(f)-1.15*s.weight(f[0]&want))
            opt=first_choices[:340]+s.rng.sample(first_choices,min(170,len(first_choices)))
            all_factors=(1<<len(pool2))-1
            for first in opt:
                missing=want & ~first[0]
                if not missing:
                    mix=[front+[first]]
                else:
                    second_choices=all_factors
                    for b in s.bits(missing):
                        second_choices &= locations[b]
                    second=[]
                    for k in s.bits(second_choices):
                        second.append(pool2[k])
                        if len(second)>=6:break
                    mix=[front+[first,other] for other in second]
                for factors in mix:
                    q,qp=s.synthesize(factors,True)
                    trials+=1
                    if len(q)<len(best[0]):
                        assert s.circuit_value(q,qp)==s.TARGET
                        best=q,qp,factors
                        path.write_text(json.dumps(best[:2]))
                        print("best",len(q),"after",trials,flush=True)
                        if len(q)<=26:return
                    if len(factors)==len(orig):
                        choices.append((len(q)+2*s.rng.random(),factors))
                    if time.monotonic()>=bound:break
                if time.monotonic()>=bound:break
            if time.monotonic()>=bound:break
        if not choices:
            if skipped==len(ix):
                break
            current=orig
        else:
            options=sorted(choices,key=lambda p:p[0])[:12]
            current=s.rng.choice(options)[1]
    print("tested",trials,"best",len(best[0]),flush=True)

if __name__=="__main__":
    run(*sys.argv[1:])
