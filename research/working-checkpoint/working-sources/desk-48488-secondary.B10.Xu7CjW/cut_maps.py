from itertools import permutations
from pathlib import Path
import json
import sys

from compress import quotient, find_npn
from secondary_cuts import TABLE, BASE, FULL, as_four


def match4(a,b):
    bits=[i for i in range(16) if a>>i&1]
    for perm in permutations(range(4)):
        relabel=[sum((i>>j&1)<<perm[j] for j in range(4)) for i in range(16)]
        for shift in range(16):
            v=sum(1<<(relabel[i]^shift) for i in bits)
            if v==b or v^65535==b:
                return dict(source_to_target=perm,flip_target_bits=shift,complement_output=v!=b)
    raise ValueError((a,b))


def decode_inputs(mask,reps):
    allowed=[x&mask for x in BASE]
    out=[]
    for s in allowed:
        if s in (0,mask):
            out.append(dict(constant=s==mask))
        else:
            row=next(dict(slot=i,original=j,negative=s!=allowed[j])
                     for i,j in enumerate(reps) if s in (allowed[j],mask^allowed[j]))
            out.append(row)
    return out


def main(d):
    report=json.loads((d/"pruned-comparisons.json").read_text())
    choices=json.loads((d/"secondary-candidates.json").read_text())
    artefacts=[]
    for r in report["cases"]:
        bymask={x["mask"]:x for x in choices[r["shape"]]}
        cuts=[]
        for k in r["chosen"]:
            item=bymask[k["mask"]].copy()
            assert item["cost"]==k["cost"]
            item["original_inputs"]=decode_inputs(item["mask"],item["representatives"])
            item["to_canonical"]=match4(item["truth4"],item["canonical4"])
            cuts.append(item)
        artefacts.append(dict(shape=r["shape"],mask=r["mask"],cuts=cuts))
    x1=FULL^(BASE[1]^BASE[5])
    source=quotient(TABLE,x1)
    offsets={}
    for i in (1,2,3,4):
        mask=FULL^(BASE[i]^BASE[5])
        y=quotient(TABLE,mask)
        match=find_npn(source,y)
        assert match
        offsets[f"{i}=5"]=dict(mask=mask,goal5=y,from_one_equals_five=match)
    print([(key,hex(info["goal5"]),info["from_one_equals_five"]) for key,info in offsets.items()])
    (d/"cut-maps.json").write_text(json.dumps(dict(cases=artefacts,sibling_primary_transfers=offsets),
                                               indent=2)+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]))
