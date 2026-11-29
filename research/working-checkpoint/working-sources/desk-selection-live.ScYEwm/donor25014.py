import itertools
import json
from pathlib import Path
import re
import sys
import time

from rewrite25014 import run, rebuild, circuit_value, FULL


def transpose(mask):
    return sum(1 << (8*c+r) for r in range(8) for c in range(8) if mask>>(8*r+c)&1)


def rows(mask):
    return [(mask>>(8*i))&255 for i in range(8)]


def read_donors(root):
    pairs = [(20349, 5580678593250014130), (20303, 15611213044641773910),
             (25005, 14516395958052687435), (20346, 8280023251922031930)]
    result = []
    for uid, mask in pairs:
        text = (root/f"L_meta_{uid}.lean").read_text()
        gates = [(tag,int(a),int(b)) for tag,a,b in
                 re.findall(r"\.(and|or),\s*\[(\d+),\s*(\d+)\]",text)]
        assert len(gates)==26, (uid,len(gates))
        assert circuit_value(gates,41)==mask
        for moved in (False,True):
            data = rows(transpose(mask) if moved else mask)
            result.append((uid,gates,data,moved,[tuple(i for i in range(8) if x>>i&1) for x in data]))
    return result


def modify_one(gates,output,want):
    value=run(gates)
    changes=value[output]^want
    if not changes:
        return gates,output
    dep=[0]*16
    for _,a,b in gates:
        dep.append((1<<a)|(1<<b)|dep[a]|dep[b])
    for i in range(16,16+len(gates)):
        care=run(gates,i)[output]^value[output]
        if changes & ~care:
            continue
        desired=(value[i]^changes)&care
        sources=[(j,v) for j,v in enumerate(value) if j!=i and not (dep[j]>>i&1)]
        for j,v in sources:
            if v&care==desired:
                return rebuild(gates,output,i,j)
        for (j,v),(k,w) in itertools.combinations(sources,2):
            if (v|w)&care==desired:
                return rebuild(gates,output,i,("or",j,k))
            if (v&w)&care==desired:
                return rebuild(gates,output,i,("and",j,k))
    return None


def main(repo,filepath):
    target=14500150567228511850
    dest=rows(target)
    index={v:i for i,v in enumerate(dest)}
    assert len(index)==8
    donors=read_donors(Path(repo))
    tried=0
    elapsed=time.monotonic()+12
    for cp in itertools.permutations(range(8)):
        cpbits=[1<<i for i in cp]
        for uid,gates,_,moved,row_bits in donors:
            frozen={}
            others=[]
            for r,items in enumerate(row_bits):
                mapped=sum(cpbits[k] for k in items)
                j=index.get(mapped)
                if j is None or j in frozen.values():
                    others.append((r,mapped))
                    if len(others)>2:
                        break
                else:
                    frozen[r]=j
            if len(others)>2:
                continue
            spare=sorted(set(range(8))-set(frozen.values()))
            for matching in itertools.permutations(spare):
                cost=sum(bin(v^dest[j]).count("1") for (_,v),j in zip(others,matching))
                if cost>8:continue
                rp=frozen|{r:j for (r,_),j in zip(others,matching)}
                indexfn=lambda k: k if k>=16 else (rp[k] if k<8 else 8+cp[k-8])
                remap=lambda k:indexfn(k^8 if moved and k<16 else k)
                copied=[(tag,remap(a),remap(b)) for tag,a,b in gates]
                hoped=modify_one(copied,41,target)
                tried+=1
                if hoped is not None and len(hoped[0])<=26:
                    assert circuit_value(*hoped)==target
                    print("donor",uid,"cost",cost,"states",tried,flush=True)
                    Path(filepath).write_text(json.dumps(hoped))
                    return
        if time.monotonic()>elapsed:
            break
    print("finite donor remappings tried",tried)

if __name__=="__main__":
    main(*sys.argv[1:])
