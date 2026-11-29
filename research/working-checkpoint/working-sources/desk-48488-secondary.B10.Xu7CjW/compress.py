from itertools import permutations
from pathlib import Path
import json
import sys

from secondary_cuts import TABLE, BASE, PRIMARY, combine, trial, short


def quotient(word, mask):
    points=sorted((a&31,a) for a in range(64) if mask>>a&1)
    assert [i for i,_ in points]==list(range(32))
    return sum((word>>a&1)<<i for i,a in points)


def find_npn(a,b):
    bits=[x for x in range(32) if a>>x&1]
    for perm in permutations(range(5)):
        p=[sum((x>>i&1)<<perm[i] for i in range(5)) for x in range(32)]
        for flip in range(32):
            v=sum(1<<(p[k]^flip) for k in bits)
            if v==b or v^4294967295==b:
                return dict(source_to_target=perm, flip_target_bits=flip,
                            complement_output=v!=b)
    return None


def main(here):
    records=json.loads((here/"comparisons.json").read_text())
    candidates=json.loads((here/"secondary-candidates.json").read_text())
    out=[]
    shape_artifact=[]
    for r in records:
        label,mask=r["shape"],r["mask"]
        target=r["recommended"]["nonlocal_rows"]
        chosen=[(d["mask"],d["cost"]) for d in r["chosen_cut_info"]]
        for a,b in sorted(chosen,key=lambda p:next(k["uses"] for k in r["chosen_cut_info"] if k["mask"]==p[0])):
            remain=[p for p in chosen if p[0]!=a]
            nxt=trial(mask,remain,1200)
            if nxt["status"]=="exhausted" and nxt["nonlocal_rows"]<=target:
                chosen=remain
        final=trial(mask,chosen)
        target_classes={c["canonical4"] for c in candidates[label]
                        if c["mask"] in dict(chosen)}
        class_only=[(c["mask"],c["cost"]) for c in candidates[label]
                    if c["canonical4"]==0x117 and c["cost"]==7]
        t=trial(mask,class_only,1200)
        print(label,"pruned",len(r["chosen_cut_info"]),"to",len(chosen),"rows",
              final["nonlocal_rows"],"NPN",sorted(target_classes),"B7 only",short(t),flush=True)
        out.append(dict(shape=label,mask=mask,compact_goal5=quotient(TABLE,mask),
                        final=short(final),only_threshold7=short(t),
                        chosen=final["bounds"],calculated_classes=sorted(target_classes)))
        shape_artifact.append(dict(id="L-meta-48488",table=TABLE,mask=mask,fuel=9,
                                  status=final["status"],bounds=final["bounds"],nodes=final["forest"]))
    print("five-input quotients",[(r["shape"],hex(r["compact_goal5"])) for r in out],flush=True)
    rename=find_npn(out[1]["compact_goal5"],out[2]["compact_goal5"])
    print("1=5 to 3=5 NPN",rename,flush=True)
    (here/"pruned-comparisons.json").write_text(json.dumps(dict(cases=out,npn=rename),indent=2)+"\n")
    (here/"pruned-subforests.json").write_text(json.dumps(shape_artifact,separators=(",",":"))+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]))
