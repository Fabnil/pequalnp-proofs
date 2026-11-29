from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json
import re
import subprocess
import sys
import time

from pair25014 import extract
from synthesize25014 import TARGET, circuit_value, coverage, generate_factors, weight


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s-1)&mask


def compatible_factors(missing):
    groups = defaultdict(set)
    for v, a, b in generate_factors():
        residual = v & missing
        if residual:
            groups[residual].add((a,b))
    for residual, entries in list(groups.items()):
        for a,b in list(entries):
            if a<256 and b>=256 and not b%256:
                # A mixed operand can contain selectors on the same side as its
                # partner if they are disjoint. These selectors do not add cells.
                for extra in submasks(255^a):
                    entries.add((a,b|extra))
                for extra in submasks(255^(b>>8)):
                    entries.add(tuple(sorted((a|(extra<<8),b))))
    groups = {c:e for c,e in groups.items() if any(c|d==missing for d in groups)}
    return groups


def choice(head, args, identity):
    if not args:
        return identity
    if len(args)==1:
        return args[0]
    return f"({head} {' '.join(args)})"


def disjunction(args):
    return choice("or",args,"false")


def conjunction(args):
    if "false" in args:
        return "false"
    return choice("and",[a for a in args if a!="true"],"true")


def symbol(mask):
    assert mask
    return f"s{mask}" if mask&(mask-1) else "true"


def emit_model(path, fixed, missing, groups, union_budget):
    goals = {x for _,a,b in fixed for x in (a,b)}
    all_roots = goals | {u for refs in groups.values() for factor in refs for u in factor}
    universe = sorted({x for w in all_roots for x in submasks(w) if x&(x-1)})
    arcs = [(a,b) for a,b in combinations(sorted(groups),2) if a|b==missing]
    assert missing not in groups and arcs
    with path.open("w") as output:
        def put(*lines):
            output.write("\n".join(lines)+"\n")
        put("(set-logic QF_FD)", "(set-option :produce-models true)",
            "(set-option :timeout 30000)")
        for x in universe:
            put(f"(declare-const {symbol(x)} Bool)")
        for goal in sorted(goals):
            put(f"(assert {symbol(goal)})")
        put(f"(assert ((_ at-most {union_budget}) {' '.join(symbol(x) for x in universe)}))")
        for whole in universe:
            subsets = list(submasks(whole))[1:]
            available = {}
            for part in subsets:
                # Descending numeric order puts proper supersets before a set.
                available[part] = symbol(part)
                if not part&(part-1):
                    continue
                rest = whole^part
                if not rest&(rest-1):
                    continue
                supersets = [part|(1<<i) for i in range(16) if (rest>>i)&1]
                name=f"d{whole}_{part}"
                expr=disjunction([symbol(part),*(available[x] for x in supersets)])
                put(f"(define-fun {name} () Bool {expr})")
                available[part]=name
            head = 1 << (whole.bit_length()-1)
            parts = [conjunction([symbol(a),available[whole^a]]) for a in subsets if a&head]
            put(f"(assert (=> {symbol(whole)} {disjunction(parts)}))")
        for c, refs in sorted(groups.items()):
            viable = sorted({conjunction([symbol(a),symbol(b)]) for a,b in refs})
            put(f"(define-fun f{c} () Bool {disjunction(viable)})")
        put(f"(assert {disjunction([conjunction([f'f{a}',f'f{b}']) for a,b in arcs])})")
        put("(check-sat)",f"(get-value ({' '.join(symbol(x) for x in universe)}))")
    print("support variables",len(universe),"residual factor groups",len(groups),
          "pairs of groups",len(arcs),"SMT bytes",path.stat().st_size,flush=True)


def read_solution(result, fixed, missing, groups, out):
    selected={int(v) for v in re.findall(r'\(s(\d+) true\)',result)}
    gates=[]
    wire={1<<i:i for i in range(16)}
    for v in sorted(selected,key=lambda s:(weight(s),s)):
        parts=[u for u in wire if u&v==u and u!=v]
        a,b=next((a,b) for a,b in combinations(parts,2) if a|b==v)
        wire[v]=16+len(gates)
        gates.append(("or",wire[a],wire[b]))
    active={}
    for c,refs in groups.items():
        for a,b in refs:
            if a in wire and b in wire:
                active[c]=(a,b)
                break
    p,q=next((p,q) for p,q in combinations(active,2) if p|q==missing)
    leaves=[]
    for a,b in [*(f[1:] for f in fixed), active[p], active[q]]:
        leaves.append(16+len(gates))
        gates.append(("and",wire[a],wire[b]))
    result_index=leaves[0]
    for q in leaves[1:]:
        gates.append(("or",result_index,q))
        result_index=15+len(gates)
    assert len(gates)<=26
    assert circuit_value(gates,result_index)==TARGET
    out.write_text(json.dumps([gates,result_index]))
    print("verified finite witness",len(gates),"gates",flush=True)


def run(where,out):
    code,index=json.loads(where.read_text())
    assert circuit_value(code,index)==TARGET
    fixed=extract(code)[:3]
    missing=TARGET&~coverage(fixed)
    groups=compatible_factors(missing)
    assert groups
    path=out.parent/"Joint25014.smt2"
    emit_model(path,fixed,missing,groups,17)
    start=time.monotonic()
    try:
        r=subprocess.run(["z3","-T:38","-memory:800",str(path)],
                          capture_output=True,text=True,timeout=45,check=False)
    except subprocess.TimeoutExpired:
        print("bounded cutoff by process timeout",flush=True)
        return
    line=r.stdout.splitlines()[:1]
    print("solver",line,"seconds",round(time.monotonic()-start,2),
          "returncode",r.returncode, "stderr",r.stderr[:200],flush=True)
    if line==["sat"]:
        read_solution(r.stdout,fixed,missing,groups,out)
    elif line not in (["unsat"],["unknown"],["timeout"]):
        print(r.stdout[:500],flush=True)


if __name__=="__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]))
