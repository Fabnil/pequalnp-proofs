from pathlib import Path
import json
import sys
import time

from factor_monotone_formulas import Formulas, dual_mask
from graft_six_input_gate import evaluate
from short_six_input_targets import INPUTS, minimal_terms


def partitions(terms):
    count=len(terms)
    for key in range(1,(1<<count)-1,2):
        a=tuple(t for i,t in enumerate(terms) if key>>i&1)
        b=tuple(t for i,t in enumerate(terms) if not key>>i&1)
        yield a,b


def search(row):
    f=row["table"]
    arena=Formulas(5)
    base=arena.candidates(tuple(row["terms"]))[0]
    best=base
    build=lambda w:len(arena.dependencies[w])
    cutoff=time.monotonic()+2.2
    count=0
    for flip,terms in enumerate((tuple(row["terms"]),tuple(minimal_terms(dual_mask(row["terms"]))))):
        configs=list(partitions(terms))
        configs.sort(key=lambda p:max(len(p[0]),len(p[1])))
        for a,b in configs:
            aa,bb=arena.candidates(a),arena.candidates(b)
            for u in aa:
                for v in bb:
                    if len(arena.dependencies[u]|arena.dependencies[v])>=build(best)-1:
                        continue
                    w=arena.combine("or",u,v)
                    if flip:
                        w=arena.dual(w)
                    if build(w)<build(best):
                        best=w
            count+=1
            if time.monotonic()>cutoff or build(best)<=12:
                break
        if time.monotonic()>cutoff or build(best)<=12:
            break
    gates,out=arena.export(best)
    assert evaluate(gates,out,INPUTS)==f
    print(row["id"],"baseline",build(base),"best",len(gates),"partitions",count,flush=True)
    return dict(row,circuit=gates,output=out)


def main(d):
    found=[]
    for row in json.loads((d/"plans.json").read_text()):
        found.append(search(row))
        (d/"partition-witnesses.json").write_text(json.dumps(found,indent=2)+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]))
