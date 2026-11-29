"""Try a bounded cover with one maximal rectangle fixed by affine symmetry."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(".pnp-local/tmp")
rows=json.loads((ROOT/"matrix-10025.json").read_text())
catalog=json.loads((ROOT/"affine-large-rectangle-orbits.json").read_text())

def cover(case,seconds,budget):
    n,m=25,30
    _,fa,fb,_=catalog[case]
    # The anchor occupies one slot. Put the remaining row masks in increasing order.
    variables_a=[[f"a{i}_{p}" for p in range(n)] for i in range(budget-1)]
    variables_b=[[f"b{i}_{l}" for l in range(m)] for i in range(budget-1)]
    names=[v for collection in [variables_a,variables_b] for rect in collection for v in rect]
    formula=["(set-logic QF_BV)",f"(set-option :timeout {seconds*1000})",f"(set-option :sat.random_seed {10025+case})"]
    formula.extend(f"(declare-fun {v} () Bool)" for v in names)
    def write(x):
        formula.append(f"(assert {x})")
    def many(op,terms):
        return f"({op} {' '.join(terms)})"
    def code(a):
        return many("concat",(f"(ite {v} #b1 #b0)" for v in reversed(a)))
    prior=None
    for a,b in zip(variables_a,variables_b):
        write(many("or",a))
        write(many("or",b))
        for p,v in enumerate(a):
            rhs=many("and",(f"(not {b[l]})" for l in range(m) if rows[p]>>l&1))
            write(f"(= {v} {rhs})")
        for l,v in enumerate(b):
            rhs=many("and",(f"(not {a[p]})" for p in range(n) if rows[p]>>l&1))
            write(f"(= {v} {rhs})")
        if prior is not None:
            write(f"(bvult {prior} {code(a)})")
        prior=code(a)
    for p in range(n):
        for l in range(m):
            if rows[p]>>l&1 or (fa>>p&1 and fb>>l&1):
                continue
            write(many("or",(f"(and {a[p]} {b[l]})" for a,b in zip(variables_a,variables_b))))
    formula+=["(check-sat)",f"(get-value ({' '.join(names)}))"]
    result=subprocess.run(["/usr/bin/nice","-n","8","/opt/homebrew/bin/z3","-in","-memory:1000"],
                          input="\n".join(formula),text=True,capture_output=True,timeout=seconds+10)
    state=result.stdout.splitlines()[0] if result.stdout else result.stderr[:150]
    print("Anchor",case,"area",catalog[case][0],"budget",budget,state,flush=True)
    if state!="sat":
        return False
    chosen=set(re.findall(r"\(([ab]\d+_\d+) true\)",result.stdout))
    witness=[(fa,fb)]
    for a,b in zip(variables_a,variables_b):
        witness.append((sum(1<<p for p,v in enumerate(a) if v in chosen),
                        sum(1<<l for l,v in enumerate(b) if v in chosen)))
    zeros={(p,l) for p in range(n) for l in range(m) if not rows[p]>>l&1}
    covered={(p,l) for a,b in witness for p in range(n) if a>>p&1 for l in range(m) if b>>l&1}
    assert covered==zeros
    (ROOT/f"affine-anchor-{budget}.json").write_text(json.dumps(witness)+"\n")
    return True

if __name__=="__main__":
    budget,seconds=int(sys.argv[1]),int(sys.argv[2])
    for case in map(int,sys.argv[3:]):
        if cover(case,seconds,budget):
            break
