from itertools import combinations
from pathlib import Path
import json
import sys

from dense48 import FULL, STOCK, TABLE, standard_families


def restrict(gates, output, domain):
    word=[x&domain for x in STOCK]
    canon=lambda x: min(x,domain^x)
    basis={canon(s) for s in word}|{0}
    derivations={}
    for op,a,b in gates:
        left,right=word[a],word[b]
        value=(left&right) if op=="and" else (left|right)
        word.append(value)
        key=canon(value)
        if key not in basis and key not in derivations:
            derivations[key]=dict(op=op,left=left,right=right,out=value)
    assert word[output]==TABLE&domain
    needed={}
    def visit(w):
        k=canon(w)
        if k not in basis and k not in needed:
            f=derivations[k]
            visit(f["left"])
            visit(f["right"])
            needed[k]=f
    visit(word[output])
    known=set(basis)
    for key,g in needed.items():
        assert canon(g["left"]) in known and canon(g["right"]) in known
        ans=g["left"]&g["right"] if g["op"]=="and" else g["left"]|g["right"]
        assert canon(ans)==key
        known.add(key)
    return list(needed.values())


def main(here,six):
    known=next(r for r in json.loads(six.read_text()) if r["id"]=="L-meta-48488")
    all_families={coords:mask for mask,coords in standard_families().items()}
    result=[]
    for group in json.loads((here/"all-orbits.json").read_text()):
        choices=[]
        for coord in group["equivalent_families"]:
            mask=FULL^all_families[tuple(coord)]
            witness=restrict(known["circuit"],known["output"],mask)
            choices.append(dict(family=coord,mask=mask,gates=witness,size=len(witness)))
        best=min(choices,key=lambda r:r["size"])
        result.append(dict(family=group["family"],best=best))
    print("existing U14 restricted cone",[(x["family"],x["best"]["size"]) for x in result],flush=True)
    (here/"inherited-upper.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
