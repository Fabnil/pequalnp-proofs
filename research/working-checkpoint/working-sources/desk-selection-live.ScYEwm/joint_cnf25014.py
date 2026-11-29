from itertools import combinations
from pathlib import Path
import json
import shutil
import subprocess
import sys
import time

from joint_support25014 import compatible_factors, read_solution, submasks
from pair25014 import extract
from synthesize25014 import TARGET, circuit_value, coverage


class CNF:
    def __init__(self, path):
        self.path=path
        self.raw=path.with_suffix(".clauses")
        self.stream=self.raw.open("w",buffering=1048576)
        self.variables=0
        self.clauses=0
        self.true=self.new()
        self.clause(self.true)

    def new(self):
        self.variables+=1
        return self.variables

    def clause(self,*lits):
        if not lits:
            raise ValueError("unexpected empty clause")
        self.stream.write(" ".join(map(str,lits))+" 0\n")
        self.clauses+=1

    def require_all(self,*lits):
        pending=tuple(dict.fromkeys(lit for lit in lits if lit!=self.true))
        if not pending:
            return self.true
        if len(pending)==1:
            return pending[0]
        label=self.new()
        for child in pending:
            self.clause(-label,child)
        return label

    def require_any(self,*lits):
        items=tuple(dict.fromkeys(lits))
        if self.true in items:
            return self.true
        if len(items)==1:
            return items[0]
        label=self.new()
        self.clause(-label,*items)
        return label

    def at_most(self,k,lits):
        old=[]
        for x in lits:
            new=[self.new() for _ in range(min(k,len(old)+1))]
            self.clause(-x,new[0])
            for i,y in enumerate(old):
                self.clause(-y,new[i])
                self.clause(-x,-y,new[i+1]) if i+1<k else self.clause(-x,-y)
            old=new

    def finish(self):
        self.stream.close()
        with self.path.open("w") as dst,self.raw.open() as src:
            dst.write(f"p cnf {self.variables} {self.clauses}\n")
            shutil.copyfileobj(src,dst)


def encode(cnf,fixed,missing,groups):
    desired={x for _,a,b in fixed for x in (a,b)}
    roots=desired|{a for v in groups.values() for p in v for a in p}
    universe=sorted({s for r in roots for s in submasks(r) if s&(s-1)})
    opt={s:cnf.new() for s in universe}
    def flag(s):
        return opt.get(s,cnf.true)

    certain=sorted({flag(s) for s in desired if s in opt})
    for lit in certain:
        cnf.clause(lit)

    needed={flag(s) for s in desired}
    cnf.at_most(17-len(certain),[a for a in opt.values() if a not in needed])

    for s in universe:
        subsets=list(submasks(s))[1:]
        can_cover={}
        for r in subsets:
            rest=s^r
            base=flag(r)
            if base==cnf.true or not rest&(rest-1):
                can_cover[r]=base
            else:
                larger=[can_cover[r|(1<<i)] for i in range(16) if rest>>i&1]
                can_cover[r]=cnf.require_any(base,*larger)
        pivot=1<<(s.bit_length()-1)
        decomps=[cnf.require_all(flag(a),can_cover[s^a]) for a in subsets if a&pivot]
        cnf.clause(-flag(s),*dict.fromkeys(decomps))

    valid = {}
    for c, pairs in sorted(groups.items()):
        valid[c]=cnf.require_any(*(cnf.require_all(flag(a),flag(b)) for a,b in pairs))
    cnf.clause(*(cnf.require_all(valid[a],valid[b])
                 for a,b in combinations(valid,2) if a|b==missing))
    return opt


def run(source,out):
    code,output=json.loads(source.read_text())
    assert circuit_value(code,output)==TARGET
    fixed=extract(code)[:3]
    missing=TARGET&~coverage(fixed)
    groups=compatible_factors(missing)
    cnf=CNF(out.parent/"Joint25014.cnf")
    opt=encode(cnf,fixed,missing,groups)
    cnf.finish()
    print("DIMACS variables",cnf.variables,"clauses",cnf.clauses,flush=True)
    start=time.monotonic()
    try:
        result=subprocess.run(["z3","-dimacs","-T:28","-memory:650",str(cnf.path)],
                              capture_output=True,text=True,timeout=33,check=False)
    except subprocess.TimeoutExpired:
        print("process timeout",flush=True)
        return
    lines=result.stdout.splitlines()
    status=lines[:1]
    print("solver",status,"seconds",round(time.monotonic()-start,2),
          "exit",result.returncode,"stderr",result.stderr[:200],flush=True)
    if status==["s SATISFIABLE"]:
        yes={int(w) for line in lines[1:] if line.startswith("v ") for w in line.split()[1:] if not w.startswith("-")}
        flags=" ".join(f"(s{s} true)" for s,v in opt.items() if v in yes)
        read_solution(flags,fixed,missing,groups,out)

if __name__=="__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]))
