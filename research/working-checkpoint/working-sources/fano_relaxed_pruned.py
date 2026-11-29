"""Search for a modified 62-column Fano trace after fixed incidence stars."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path('.pnp-local/tmp')
DESK = Path('.pnp-local/public/row-L-meta-4650.fano-targets.json')
FULL = (1 << 62) - 1
GOAL = (1 << 21) - 1
NORMAL = (1 << 58) - 1
statement = json.loads(DESK.read_text())['gaps'][0]['statement']
COLUMNS = list(map(int, re.findall(r'\((\d+) : ℕ\)', statement[statement.index('[(2594090'):statement.index('];')])))
assert len(COLUMNS) == 14


def gate(wires, op, a, b):
    x, y = wires[a], wires[b]
    if op == 'or':
        return x | y
    z = (x & y) & ((1 << 60) - 1)
    for hi, lo in ((60, 58), (61, 59)):
        z |= (int(bool((x >> hi & 1) and (y >> lo & 1)) or bool((x >> lo & 1) and (y >> hi & 1))) << hi)
    return z


def initial(side, remain):
    wires = COLUMNS[:]
    gs = []
    def add(op, a, b):
        gs.append((op, a, b))
        wires.append(gate(wires, op, a, b))
        return len(wires) - 1
    stars = []
    for u in range(1, 7):
        if u in remain:
            continue
        a = u + 7 * side
        ns = [v + 7*(1-side) for v in range(7) if ((u-v) if side==0 else (v-u))%7 in {0,1,3}]
        nodes = add('or', add('or', ns[0], ns[1]), ns[2])
        stars.append(add('and', a, nodes))
    aggregate = stars[0]
    for last in stars[1:]:
        aggregate = add('or', aggregate, last)
    assert wires[aggregate] | GOAL == GOAL and not (wires[aggregate] & 1)
    return gs, wires, aggregate


def word(value):
    return f'(_ bv{value} 62)'


def bit(s, i):
    return f'((_ extract {i} {i}) {s})'


def select(v, names):
    expr = names[-1]
    for j in reversed(range(len(names)-1)):
        expr = f'(ite (= {v} (_ bv{j} 6)) {names[j]} {expr})'
    return expr


def meet(x, y):
    def channel(high, low):
        return f'(bvor (bvand {bit(x,high)} {bit(y,low)}) (bvand {bit(x,low)} {bit(y,high)}))'
    return f'(concat {channel(61,59)} (concat {channel(60,58)} ((_ extract 59 0) (bvand {x} {y}))))'


def search(side, remain, seconds):
    gs, ws, aggregate = initial(side, remain)
    budget = 27 - len(gs) - 1
    care = FULL ^ ws[aggregate]
    sources = {}
    for j, value in enumerate(ws):
        projected = value & care
        if projected & NORMAL:
            sources.setdefault(projected, j)
    stock_indices = list(sources.values())
    start = len(stock_indices)
    formula = ['(set-logic QF_BV)', f'(set-option :timeout {seconds*1000})', '(set-option :sat.random_seed 4650)']
    def emit(x):
        formula.append(x)
    def require(x):
        emit(f'(assert {x})')
    def statement_list(op, terms):
        return f'({op} {" ".join(terms)})'
    names = list(map(word, sources))
    result_values = []
    users = [[] for _ in range(budget)]
    pair_ands = []
    for i in range(budget):
        j = start+i
        a, b, choice = f'a{i}', f'b{i}', f'o{i}'
        result_values.extend((a,b,choice))
        for name in (a,b):
            emit(f'(declare-fun {name} () (_ BitVec 6))')
        emit(f'(declare-fun {choice} () Bool)')
        require(f'(bvult {a} {b})')
        require(f'(bvult {b} (_ bv{j} 6))')
        for l in range(i):
            users[l].append(f'(or (= {a} (_ bv{start+l} 6)) (= {b} (_ bv{start+l} 6)))')
        emit(f'(define-fun ax{i} () (_ BitVec 62) {select(a,names)})')
        emit(f'(define-fun bx{i} () (_ BitVec 62) {select(b,names)})')
        ax, bx = f'ax{i}', f'bx{i}'
        value = f'w{i}'
        emit(f'(declare-fun {value} () (_ BitVec 62))')
        require(f'(= {value} (ite {choice} (bvor {ax} {bx}) {meet(ax,bx)}))')
        pair_ands.append(f'(ite (and (not {choice}) (= {bit(value,0)} #b1)) (_ bv1 6) (_ bv0 6))')
        require(f'(not (= ((_ extract 57 0) {value}) (_ bv0 58)))')
        if i:
            direct = f'(or (= {a} (_ bv{j-1} 6)) (= {b} (_ bv{j-1} 6)))'
            require(f'(or {direct} (bvult ((_ extract 57 0) w{i-1}) ((_ extract 57 0) {value})))')
        # Remove functionally duplicate gates on the unmodified 58 tests.
        for earlier in names:
            require(f'(not (= ((_ extract 57 0) {value}) ((_ extract 57 0) {earlier})))')
        names.append(value)
    for choices in users[:-1]:
        require(statement_list('or', choices))
    require(f'(= {names[-1]} {word(GOAL & care)})')
    require(f'(bvuge {statement_list("bvadd", pair_ands)} (_ bv3 6))')
    emit('(check-sat)')
    emit(f'(get-value ({" ".join(result_values)}))')
    proc=subprocess.run(['/usr/bin/nice','-n','8','/opt/homebrew/bin/z3','-in','-memory:850'],
                        input='\n'.join(formula),text=True,capture_output=True,timeout=seconds+12)
    verdict=proc.stdout.splitlines()[0] if proc.stdout else proc.stderr[:220]
    print('side',side,'open centers',(0,*remain),'open gates',budget,verdict,flush=True)
    if verdict != 'sat':
        return False
    got=dict(re.findall(r'\(([abo]\d+) (true|false|#b[01]+|#x[0-9a-f]+)\)',proc.stdout))
    def get_index(name):
        raw=got[name]; return int(raw[2:],2 if raw[1]=='b' else 16)
    indices = stock_indices.copy()
    for i in range(budget):
        op = 'or' if got[f'o{i}']=='true' else 'and'
        a,b=indices[get_index(f'a{i}')],indices[get_index(f'b{i}')]
        assert a!=b and max(a,b)<len(ws)
        gs.append((op,a,b)); ws.append(gate(ws,op,a,b)); indices.append(len(ws)-1)
    gs.append(('or',aggregate,len(ws)-1)); ws.append(gate(ws,*gs[-1]))
    assert len(gs)==27 and gs[0][0]=='or' and ws[-1]==GOAL
    (ROOT/'L-meta-4650.witness.json').write_text(json.dumps(gs)+'\n')
    return True


if __name__=='__main__':
    duration=int(sys.argv[1]); side=int(sys.argv[2]); variants=sys.argv[3:]
    for selected in variants:
        if search(side,tuple(map(int,selected)),duration):
            break
