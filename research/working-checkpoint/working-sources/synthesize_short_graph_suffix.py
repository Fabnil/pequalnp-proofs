"""Try a smaller monotone witness by replacing the tail of a known graph circuit."""
import json
from pathlib import Path
import random
import re
import subprocess
import sys

ROOT = Path('.pnp-local/tmp')
sys.path.insert(0,str(ROOT.resolve()))
from construct_graph_upper import exact_cover, evaluate, graph_mask, input_masks


def test_rows(edges):
    positive = [(1<<a)|(1<<b) for a,b in edges]
    independent = {a for a in range(256) if all(a&e!=e for e in positive)}
    negative = sorted(a for a in independent if all(a|1<<i not in independent for i in range(8) if not a>>i&1))
    assert (set(positive) & independent) == set()
    rows = positive + negative
    roots = [sum(1<<j for j,row in enumerate(rows) if row>>i&1) for i in range(8)]
    return roots, (1<<len(positive))-1, len(rows)


def trim(gs):
    seen = set()
    def visit(i):
        if i>=8 and i not in seen:
            seen.add(i); _,a,b=gs[i-8]; visit(a); visit(b)
    visit(len(gs)+7)
    policy=dict((i,i) for i in range(8))
    output=[]
    for i in sorted(seen):
        op,a,b=gs[i-8]; policy[i]=len(output)+8
        output.append((op,policy[a],policy[b]))
    return output


def search(g, fixed, total, seconds):
    init,want,width = test_rows(g['edges'])
    known = evaluate(fixed,init)
    slots = total-len(fixed)
    start = len(known)
    def num(v): return f'(_ bv{v} {width})'
    def ix(v): return f'(_ bv{v} 5)'
    def union(op, values): return f'({op} {" ".join(values)})'
    data = ['(set-logic QF_BV)', f'(set-option :timeout {seconds*1000})', '(set-option :sat.random_seed 42630)']
    def put(x): data.append(x)
    def req(x): put(f'(assert {x})')
    vals = [num(v) for v in known]
    watches = [[] for _ in range(slots)]
    model = []
    for r in range(slots):
        i,j,o,v = f'a{r}',f'b{r}',f'o{r}',f'w{r}'
        model.extend([i,j,o]);
        for k in (i,j): put(f'(declare-fun {k} () (_ BitVec 5))')
        put(f'(declare-fun {o} () Bool)')
        put(f'(declare-fun {v} () (_ BitVec {width}))')
        req(f'(bvult {i} {j})'); req(f'(bvult {j} {ix(start+r)})')
        def lookup(a):
            t=vals[-1]
            for k in reversed(range(len(vals)-1)): t=f'(ite (= {a} {ix(k)}) {vals[k]} {t})'
            return t
        put(f'(define-fun aX{r} () (_ BitVec {width}) {lookup(i)})')
        put(f'(define-fun bX{r} () (_ BitVec {width}) {lookup(j)})')
        req(f'(= {v} (ite {o} (bvor aX{r} bX{r}) (bvand aX{r} bX{r})))')
        req(f'(not (= (bvand {v} {num(want)}) {num(0)}))')
        for value in vals:
            req(f'(not (= {v} {value}))')
        for k in range(r):
            watches[k].append(f'(or (= {i} {ix(start+k)}) (= {j} {ix(start+k)}))')
        if r:
            req(f'(or (= {i} {ix(start+r-1)}) (= {j} {ix(start+r-1)}) (bvult w{r-1} {v}))')
        vals.append(v)
    for event in watches[:-1]:
        req(union('or',event) if len(event)>1 else event[0])
    req(f'(= {vals[-1]} {num(want)})')
    put('(check-sat)'); put(f'(get-value ({" ".join(model)}))')
    solver=subprocess.run(['/usr/bin/nice','-n','8','/opt/homebrew/bin/z3','-in','-memory:700'],
                          input='\n'.join(data),text=True,capture_output=True,timeout=seconds+12)
    tag=solver.stdout.splitlines()[0] if solver.stdout else solver.stderr[:180]
    print(g['id'],total,'gates, prefix',len(fixed),tag,flush=True)
    if tag!='sat': return None
    fields=dict(re.findall(r'\(([abo]\d+) (true|false|#b[01]+|#x[0-9a-f]+)\)',solver.stdout))
    def lookup(k):
        v=fields[k]; return int(v[2:], 2 if v[1]=='b' else 16)
    gates=fixed+ [('or' if fields[f'o{i}']=='true' else 'and',lookup(f'a{i}'),lookup(f'b{i}')) for i in range(slots)]
    gates=trim(gates)
    inputs=input_masks(8)
    assert evaluate(gates,inputs)[-1] == graph_mask(g['edges'],inputs)
    assert len(gates)<=total
    return gates


if __name__=='__main__':
    program=Path('.pnp-local/runs/binary-bound-one-gap.monitor-0724.json')
    targets={g['id']:g for g in json.loads(program.read_text())}
    rng=random.Random(1488592)
    seconds=int(sys.argv[1]); args=sys.argv[2:]
    hits=[]
    for item in args:
        identifier, fixed = item.split(':')
        g=targets[identifier]; cap=g['lower']
        prefix,upper=exact_cover(g['edges'],cap,rng,90)
        if not prefix:
            print(identifier,'missing known seed',flush=True); continue
        open_budget=min(int(fixed),cap-1)
        result=search(g,prefix[:open_budget],cap,seconds)
        if result:
            hits.append(dict(g,witness=result,witness_size=len(result)))
            (ROOT/'binary-bound-short-suffix-witnesses.json').write_text(json.dumps(hits,indent=2)+'\n')
            break
