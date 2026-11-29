from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import subprocess
import sys
import time

from build_restriction_forest import read_certificate

TABLE=18368186892755183744
FULL=(1<<64)-1
BASE=tuple(sum(1<<x for x in range(64) if x>>i&1) for i in range(6))
PRIMARY=(("0!=5",BASE[0]^BASE[5]),
         ("1=5",FULL^(BASE[1]^BASE[5])),
         ("3=5",FULL^(BASE[3]^BASE[5])))
ROOT=Path(".pnp-local")
SOURCE=ROOT/"runs/restriction-12.identifications.json"
SEARCH=ROOT/"tmp/restricted_binary_search"
ORACLE=ROOT/"tmp/four_input_binary_cost"


def nbits(x):
    return bin(x).count("1")


def as_four(mask):
    reps={}
    for i,x in enumerate(BASE):
        a=x&mask
        key=min(a,mask^a)
        if key:
            reps.setdefault(key,i)
    usable=tuple(sorted(reps.values()))
    assert len(usable)==4
    points=sorted((sum((a>>j&1)<<k for k,j in enumerate(usable)),a)
                  for a in range(64) if mask>>a&1)
    assert [i for i,_ in points]==list(range(16))
    table=sum((TABLE>>a&1)<<i for i,a in points)
    return table,usable


def maps4():
    for p in permutations(range(4)):
        for shift in range(16):
            yield tuple(shift ^ sum((a>>i&1)<<p[i] for i in range(4)) for a in range(16))


def canon_map(rows):
    maps=tuple(maps4())
    result={}
    for y in rows:
        positive=[i for i in range(16) if y>>i&1]
        orbit=(sum(1<<p[i] for i in positive) for p in maps)
        result[y]=min(min(a,65535^a) for a in orbit)
    return result


def generate(parent):
    masks={}
    for i, x in enumerate(BASE):
        for bit in (0,1):
            m=parent&(x if bit else FULL^x)
            if nbits(m)==16:
                masks.setdefault(m,f"x{i}={bit}")
    for i,j in combinations(range(6),2):
        unequal=BASE[i]^BASE[j]
        for eq in (True,False):
            m=parent&((FULL^unequal) if eq else unequal)
            if nbits(m)==16:
                masks.setdefault(m,f"x{i}{'=' if eq else '!='}x{j}")
    answer=[]
    for m,label in sorted(masks.items()):
        tt,perm=as_four(m)
        if tt not in (0,65535):
            answer.append(dict(mask=m,restriction=label,truth4=tt,representatives=perm))
    return answer


def query_exact_four(candidates, here):
    canonical=canon_map({v["truth4"] for v in candidates})
    targets=sorted(set(canonical.values()))
    args=[str(ORACLE)]
    p=subprocess.run(args,input="".join(f"{t}\n" for t in targets),check=True,
                     capture_output=True,text=True,timeout=8)
    answers=dict(tuple(map(int,line.split())) for line in p.stdout.splitlines())
    assert answers.keys()==set(targets)
    (here/"four-costs.json").write_text(json.dumps(answers,indent=2)+"\n")
    for row in candidates:
        row["canonical4"]=canonical[row["truth4"]]
        row["cost"]=answers[row["canonical4"]]
    print("four-input canonical tables",len(targets),
          "cost histogram",dict(Counter(answers.values())),flush=True)


def combine(old,new):
    bymask=dict(old)
    for row in new:
        m,v=row["mask"],row["cost"]
        if v>0:
            bymask[m]=max(v,bymask.get(m,0))
    return list(bymask.items())


def trial(parent, cuts, limit_ms=1800):
    args=[TABLE,parent,9,len(cuts),limit_ms,*[x for a,b in cuts for x in (a,b)]]
    start=time.monotonic()
    try:
        run=subprocess.run([str(SEARCH),"--masked-certificate"],
                           input=" ".join(map(str,args))+"\n",
                           capture_output=True,text=True,timeout=limit_ms/1000+1.0,check=True)
    except subprocess.TimeoutExpired:
        return dict(status="process timeout", seconds=round(time.monotonic()-start,4))
    status,nonlocal_rows,bounds,forest=read_certificate(run.stdout)
    calls=int(run.stdout.splitlines()[0].split()[3])
    return dict(status=status,seconds=round(time.monotonic()-start,4),
                search_calls=calls,nonlocal_rows=nonlocal_rows,bounds=bounds,forest=forest)


def short(x):
    return {k:v for k,v in x.items() if k not in {"forest","bounds"}}


def main(here):
    loaded=json.loads(SOURCE.read_text())[str(TABLE)]
    all_old=loaded["cuts"]
    raw={label:generate(m) for label,m in PRIMARY}
    query_exact_four([c for group in raw.values() for c in group],here)
    (here/"secondary-candidates.json").write_text(json.dumps(raw,indent=2)+"\n")
    results=[]
    certificates=[]
    end=time.monotonic()+21
    for label,m in PRIMARY:
        inherited=[(w,b) for w,b in all_old if w!=m and w&m==w and b<10]
        both=combine(inherited,raw[label])
        baseline=trial(m,inherited)
        improved=trial(m,both)
        new_map={c["mask"]:c for c in raw[label] if c["cost"]>dict(inherited).get(c["mask"],0)}
        print(label,"inherited",len(inherited),"new",len(new_map),
              "baseline",short(baseline),"augmented",short(improved),flush=True)
        record=dict(shape=label, mask=m, baseline=short(baseline), augmented=short(improved))
        saved=improved
        if improved["status"]=="exhausted":
            used=sorted((x for x in improved["bounds"] if x["mask"] in new_map),
                        key=lambda x:(-x["uses"],-x["cost"],x["mask"]))
            record["used_new"]=[dict(new_map[x["mask"]],uses=x["uses"]) for x in used]
            used_nlp=len(used)
            if used_nlp and time.monotonic()<end:
                top=trial(m,combine(inherited,[new_map[x["mask"]] for x in used[:min(3,used_nlp)]]))
                record["three_new"]=short(top)
                print(label,"first",min(3,used_nlp),"new only",short(top),flush=True)
                if top.get("status")=="exhausted":
                    augmented_rows=improved["nonlocal_rows"]
                    if top["nonlocal_rows"]<=augmented_rows+max(6,augmented_rows//20):
                        saved=top
            record["recommended"]=short(saved)
            record["chosen_cut_info"]=saved["bounds"]
            certificates.append(dict(id=loaded["id"],table=TABLE,mask=m,fuel=9,
                                     status=saved["status"],bounds=saved["bounds"],nodes=saved["forest"]))
        results.append(record)
        (here/"comparisons.json").write_text(json.dumps(results,indent=2)+"\n")
        (here/"secondary-subforests.json").write_text(json.dumps(certificates,separators=(",",":"))+"\n")


if __name__=="__main__":
    main(Path(sys.argv[1]))
