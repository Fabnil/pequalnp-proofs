"""Try replacing several rectangles by a smaller cover of their residual cells."""
from itertools import combinations
import json
from pathlib import Path
import random
import time

root=Path(".pnp-local/tmp")
ones=json.loads((root/"matrix-10025.json").read_text())
cover=[tuple(p) for p in json.loads((root/"affine-cover-18.json").read_text())]
n,m=25,30
full=(1<<m)-1
zeros=[full^v for v in ones]
goal=sum(z<<(i*m) for i,z in enumerate(zeros))
rng=random.Random(10025)

def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

def area(box):
    return sum(box[1]<<(p*m) for p in indices(box[0]))

def closure(rows,cols):
    assert all(cols&zeros[p]==cols for p in indices(rows))
    larger=full
    for p in indices(rows):
        larger&=zeros[p]
    return sum(1<<p for p,z in enumerate(zeros) if z&larger==larger),larger

def compact_color(cells,k,expires):
    vs=list(indices(cells))
    adjacency=[]
    for e in vs:
        p,l=divmod(e,m)
        adjacency.append(sum(1<<j for j,f in enumerate(vs) if
                             ones[p]>>(f%m)&1 or ones[f//m]>>l&1))
    bins=[0]*k
    degrees=[bin(v).count("1") for v in adjacency]
    seen=0
    def visit(remaining,used):
        nonlocal seen
        seen+=1
        if seen>3500 or time.monotonic()>=expires:
            return False
        if not remaining:
            return True
        ranks=[]
        for j in indices(remaining):
            available=[c for c in range(used) if not (bins[c]&adjacency[j])]
            if used<k:
                available.append(used)
            if not available:
                return False
            ranks.append((len(available),-degrees[j],j,available))
        _,_,j,available=min(ranks)
        q=1<<j
        for c in available:
            bins[c]|=q
            if visit(remaining^q,max(c+1,used)):
                return True
            bins[c]^=q
        return False
    if not visit((1<<len(vs))-1,0):
        return None
    result=[]
    for bits in bins:
        if bits:
            rows,cols=0,0
            for j in indices(bits):
                p,l=divmod(vs[j],m)
                rows|=1<<p
                cols|=1<<l
            result.append(closure(rows,cols))
    return result

def repair(witness,seconds):
    end=time.monotonic()+seconds
    while len(witness)>15 and time.monotonic()<end:
        box_areas=[area(r) for r in witness]
        improved=False
        for k in (2,3,4,5):
            options=list(combinations(range(len(witness)),k))
            if k>=4:
                rng.shuffle(options)
            for removed in options:
                if time.monotonic()>end:
                    return witness
                remain=[c for i,c in enumerate(witness) if i not in removed]
                missing=goal
                for i,v in enumerate(box_areas):
                    if i not in removed:
                        missing&=~v
                new=compact_color(missing,k-1,end)
                if new is not None:
                    candidate=remain+new
                    test=goal
                    for rect in candidate:
                        mask=area(rect)
                        assert mask&~goal==0
                        test&=~mask
                    assert not test
                    witness=candidate
                    improved=True
                    print("Improved the cover to",len(witness),"rectangles",flush=True)
                    (root/f"affine-cover-{len(witness)}.json").write_text(json.dumps(witness)+"\n")
                    break
            if improved:
                break
        if not improved:
            break
    return witness

if __name__=="__main__":
    print("Best repair size",len(repair(cover,85)),flush=True)
