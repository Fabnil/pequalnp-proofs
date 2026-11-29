from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import subprocess
import sys
import time

from build_restriction_forest import read_certificate

TABLE=18368186892755183744
FULL=(1<<64)-1
STOCK=tuple(sum(1<<r for r in range(64) if r>>i&1) for i in range(6))
ROOT=Path(".pnp-local")
SOURCES=ROOT/"runs"
SEARCH=ROOT/"tmp/restricted_binary_search"


def permute(w, p):
    return sum(1<<p[i] for i in range(64) if w>>i&1)


def canon(w):
    return min(w,w^FULL)


def minterm(i,j,a,b):
    return (STOCK[i] if a else FULL^STOCK[i]) & (STOCK[j] if b else FULL^STOCK[j])


def countset(x):
    return bin(x).count("1")


def standard_families():
    return {minterm(i,j,a,b):(i,j,a,b)
            for i,j in combinations(range(6),2) for a in (0,1) for b in (0,1)}


def first_gate(move, stock):
    i,j,op=move>>8,(move>>4)&15,(move>>2)&3
    x,y=stock[i],stock[j]
    w=(x&y,x|y,x&~y,y&~x)[op]
    return w if countset(w)==16 else FULL^w


def rank_from_root():
    stock=sorted(canon(s) for s in STOCK)
    rows=json.loads((SOURCES/"L-meta-48488.restricted-forest12.json").read_text())["nodes"]
    assert rows[0]["parent"]==0 and rows[0]["token"]==63
    inherited=[None]
    heat=Counter()
    for idx, node in enumerate(rows[1:],1):
        parent=node["parent"]-1
        assert 0<=parent<idx
        dropped=first_gate(node["token"],stock) if parent==0 else inherited[parent]
        inherited.append(dropped)
        heat[dropped]+=1
    assert sum(heat.values())==len(rows)-1
    return heat


def get_cuts(drop,cuts):
    m=FULL^drop
    return [(s,b) for s,b in cuts if s!=m and s&m==s and b<12]


def candidates(cuts):
    q=json.loads((SOURCES/"L-meta-48488.restricted-quotient13.json").read_text())
    sym=q["symmetries"]
    assert len(sym)==8
    for p in sym:
        assert sorted(p)==list(range(64))
        assert canon(permute(TABLE,p))==canon(TABLE)
        assert {canon(permute(x,p)) for x in STOCK}=={canon(x) for x in STOCK}
    base=standard_families()
    assert len(base)==60
    counts=rank_from_root()
    wait=set(base)
    groups=[]
    while wait:
        m=min(wait)
        orbit=sorted({permute(m,p) for p in sym})
        assert all(x in wait for x in orbit)
        wait.difference_update(orbit)
        def merit(x):
            s=get_cuts(x,cuts)
            return (sum(b==10 for _,b in s), sum(b==9 for _,b in s),
                    sum(b>=7 for _,b in s),counts[x],-x)
        pick=max(orbit,key=merit)
        own=get_cuts(pick,cuts)
        groups.append(dict(drop=pick,mask=FULL^pick,
                           family=base[pick],root_rows=sum(counts[x] for x in orbit),
                           representative_rows=counts[pick],
                           equivalent_families=[base[x] for x in orbit],
                           inherited=own))
    groups.sort(key=lambda g:(-g["root_rows"],-len(g["inherited"]),g["family"]))
    return groups


def check_case(record,here,k,ms):
    domain=record["mask"]
    assert countset(domain)==48
    cuts=record["inherited"]
    params=[TABLE,domain,11,len(cuts),ms,*[x for pair in cuts for x in pair]]
    job=" ".join(map(str,params))+"\n"
    infile=here/f"case{k}.input"
    logfile=here/f"case{k}.log"
    seconds=None
    if infile.exists() and logfile.exists() and infile.read_text()==job:
        answer=logfile.read_text()
    else:
        infile.write_text(job)
        start=time.monotonic()
        try:
            r=subprocess.run([str(SEARCH),"--masked-certificate"],
                             input=job,capture_output=True,text=True,check=True,timeout=ms/1000+1)
        except subprocess.TimeoutExpired:
            return dict(record,status="process timeout",seconds=round(time.monotonic()-start,3)),None
        seconds=round(time.monotonic()-start,3)
        answer=r.stdout
        logfile.write_text(answer)
    data,count=read_certificate(answer,"L-meta-48488",domain)
    stat,bounds,forest=data["status"],data["bounds"],data["nodes"]
    header=answer.splitlines()[0].split()
    res=dict(record,status=stat,seconds=seconds,
             search_calls=int(header[3]),nonlocal_rows=count,
             closed_by_bounds=int(header[5]),used_bounds=bounds)
    if stat=="witness":
        res["gate_count"]=len(header[6:])
    cert=None
    if stat=="exhausted":
        cert=dict(id="L-meta-48488",table=TABLE,mask=domain,fuel=11,status=stat,
                  bounds=bounds,nodes=forest)
    return res,cert


def main(here, max_cases):
    cuts=json.loads((SOURCES/"restriction-48488-plan13-strong.json").read_text())[str(TABLE)]["cuts"]
    todo=candidates(cuts)
    (here/"all-orbits.json").write_text(json.dumps(todo,indent=2)+"\n")
    print("orbits",len(todo),"weights",[(g["family"],g["root_rows"]) for g in todo],flush=True)
    logs=[]
    certs=[]
    deadline=time.monotonic()+18
    for k,record in enumerate(todo[:max_cases]):
        if time.monotonic()>=deadline:
            break
        res,cert=check_case(record,here,k,2600)
        logs.append(res)
        if cert:
            certs.append(cert)
        print(k,"drop",record["family"],"first-family rows",record["root_rows"],
              "cuts",len(record["inherited"]),"status",res["status"],"rows",res.get("nonlocal_rows"),
              "calls",res.get("search_calls"),"witness_size",res.get("gate_count"),
              "seconds",res["seconds"],flush=True)
        (here/"trials.json").write_text(json.dumps(logs,indent=2)+"\n")
        (here/"dense48-certificates.json").write_text(json.dumps(certs,separators=(",",":"))+"\n")
        if cert and len(cert["nodes"])<200:
            break


if __name__=="__main__":
    main(Path(sys.argv[1]),int(sys.argv[2]))
