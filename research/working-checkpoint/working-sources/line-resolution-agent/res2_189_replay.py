"""Targeted exact Res(2) replay of city-ships' immutable asymmetric 51-line data."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from time import monotonic
import json
import re

ROOT = Path(__file__).parent
LITS = tuple(range(24))
TERM_LITS = [(i,) for i in LITS] + list(combinations(LITS, 2))
TERM_MASKS = [sum(1 << i for i in term) for term in TERM_LITS]
TERM_CODE = {it: 1 << i for i, it in enumerate(TERM_MASKS)}
COMPLEMENT = [sum(1 << ((i + 12) % 24) for i in term) for term in TERM_LITS]
SINGLETONS = (1 << 24) - 1


def bits(number):
    while number:
        bit = number & -number
        number ^= bit
        yield bit.bit_length() - 1, bit


def strict_subsets(word):
    current = word
    while current:
        current = (current - 1) & word
        yield current


def cuts(a, b):
    units = b & SINGLETONS
    for t, bit in bits(a):
        neg = COMPLEMENT[t]
        if neg & units == neg:
            yield (a ^ bit) | (b ^ neg), 'cut', t, -1


def introductions(a, b):
    for t, tbit in bits(a):
        for u, ubit in bits(b):
            combined = TERM_CODE.get(TERM_MASKS[t] | TERM_MASKS[u])
            if combined is not None:
                yield (a ^ tbit) | (b ^ ubit) | combined, 'andIntro', t, u


def eliminations(a):
    for t, bit in bits(a & ~SINGLETONS):
        for u in TERM_LITS[t]:
            yield (a ^ bit) | (1 << u), 'andElim', t, u


def decode_term(s):
    lits = re.findall(r'\(\((\d+), (\d+)\), (true|false)\)', s)
    assert 1 <= len(lits) <= 2
    return TERM_CODE[sum(1 << (3 * int(p) + int(h) + (12 if pol == 'false' else 0))
                         for p, h, pol in lits)]


def parse():
    text = (ROOT / 'PigeonholeAsymmetric51.peer.lean').read_text()
    index = {}
    for i, rhs in re.findall(r'^def l(\d+) : KLine V := ([^\n]*)$', text, re.M):
        ts = re.findall(r'\{([^{}]*)\} : KTerm V', rhs)
        if not ts:
            assert rhs == ' (∅ : KLine V)' or rhs == '(∅ : KLine V)'
        index[int(i)] = sum(map(decode_term, ts))
    pool = [index[i] for i in range(51)]
    axioms = [7 << (3*p) for p in range(4)] + [
        (1 << (12 + 3*p + h)) | (1 << (12 + 3*q + h))
        for h in range(3) for p, q in combinations(range(4), 2)]
    assert pool[:22] == axioms and len(set(pool)) == 51 and pool[-1] == 0
    selected = []
    string = r'^  exact IsResKDerivation\.(andIntro|cut) \(C := l(\d+)\) \(D := l(\d+)\) \(R := l(\d+)\)'
    for rule, a, b, r in re.findall(string, text, re.M):
        a, b, r = map(int, (a, b, r))
        assert a < r and b < r
        results = cuts(pool[a], pool[b]) if rule == 'cut' else introductions(pool[a], pool[b])
        assert any(result == pool[r] for result, *_ in results), (r, rule, a, b)
        selected.append((r, rule, a, b))
    assert [step[0] for step in selected] == list(range(22,51))
    return pool


def add_inferences(available, candidates, new):
    for result, rule, t, u in eliminations(new):
        candidates.setdefault(result, (rule, new, None, t, u))
    for other in available:
        for a,b in ((new,other),(other,new)):
            for rule_results in (cuts(a,b), introductions(a,b)):
                for result, rule, t, u in rule_results:
                    candidates.setdefault(result, (rule, a, b, t, u))
    available[new] = None


def make_stock(lines):
    stock, one_step = {}, {}
    for line in lines:
        add_inferences(stock, one_step, line)
    return stock, one_step


def emit_if_short(witnesses, reason):
    if 0 not in witnesses:
        return False
    order, seen = [], set()

    def visit(line):
        if line in seen:
            return
        seen.add(line)
        rule, a, b, t, u = witnesses[line]
        if a is not None:
            visit(a)
        if b is not None:
            visit(b)
        order.append(line)

    visit(0)
    if len(order) > 50:
        return False
    result = []
    pos = {}
    for line in order:
        rule, a, b, t, u = witnesses[line]
        if rule == 'cut':
            assert (line, rule, t, u) in list(cuts(a,b))
        if rule == 'andIntro':
            assert (line, rule, t, u) in list(introductions(a,b))
        if rule == 'andElim':
            assert (line, rule, t, u) in list(eliminations(a))
        if rule == 'weak':
            assert a & line == a
        rec = {'terms':[TERM_MASKS[i] for i,_ in bits(line)], 'rule':rule,
               'parents':[pos[p] for p in (a,b) if p is not None],
               'pivots':[TERM_MASKS[p] for p in (t,u) if p >= 0]}
        pos[line] = len(result)
        result.append(rec)
    (ROOT / 'res2_189_le50.json').write_text(json.dumps(result, indent=2)+'\n')
    print('VALID',len(result),reason,flush=True)
    return True


def old_delete(pool):
    axioms = {l:('ax', None, None, -1, -1) for l in pool[:22]}
    for drop in range(22,50):
        stock, one_step = make_stock(axioms)
        witnesses = dict(axioms)
        waiting = [l for i,l in enumerate(pool[22:],22) if i != drop]
        while waiting and 0 not in witnesses:
            nxt = []
            for line in waiting:
                proof = one_step.get(line)
                if proof is None:
                    stronger = next((z for z in strict_subsets(line) if z in stock), None)
                    if stronger is not None:
                        proof = ('weak', stronger, None, -1, -1)
                if proof is None:
                    nxt.append(line)
                else:
                    witnesses[line] = proof
                    add_inferences(stock, one_step, line)
            if len(nxt) == len(waiting):
                break
            waiting = nxt
        if emit_if_short(witnesses, f'delete old line {drop+1}'):
            return True
    print('No old-line-only deletion',flush=True)
    return False


def projection_replay(pool):
    axioms = {l:('ax',None,None,-1,-1) for l in pool[:22]}
    initial_stock, initial_one_step = make_stock(axioms)
    prefix_witness = dict(axioms)
    tried = 0
    for index in range(22,50):
        target = pool[index]
        stronger = [l for l in strict_subsets(target)
                    if l in initial_stock or l in initial_one_step]
        for alternative in stronger:
            for prefer_original in (False, True):
                tried += 1
                stock, steps = dict(initial_stock), dict(initial_one_step)
                witness = dict(prefix_witness)
                if alternative not in stock:
                    witness[alternative] = steps[alternative]
                    add_inferences(stock, steps, alternative)
                for line in pool[index+1:]:
                    options = list(strict_subsets(line))
                    current = [x for x in [line, *options] if x in stock]
                    if current:
                        continue
                    if prefer_original and line in steps:
                        chosen = line
                    else:
                        admissible = [x for x in [line, *options] if x in steps]
                        if not admissible:
                            break
                        chosen = min(admissible, key=lambda x:(bin(x).count('1'), x))
                    witness[chosen] = steps[chosen]
                    add_inferences(stock, steps, chosen)
                if emit_if_short(witness, f'replay at line {index+1}'):
                    return True
        prefix_witness[target] = initial_one_step[target]
        add_inferences(initial_stock, initial_one_step, target)
    print('Projection attempts',tried,flush=True)
    return False


def rethread_one(pool):
    positions = {line:i for i,line in enumerate(pool)}
    axioms = (1 << 22) - 1
    all_old = (1 << len(pool)) - 1
    empty = 1 << positions[0]
    old_options = [dict() for _ in pool]
    fresh_options = defaultdict(dict)
    max_size = max(bin(x).count('1') for x in pool) + 2
    old_terms = 0
    for line in pool:
        old_terms |= line

    def record(result, rule, a, b, t, u):
        if result in (a,b) or bin(result).count('1') > max_size:
            return
        deps = (1 << positions[a]) | ((1 << positions[b]) if b is not None else 0)
        options = old_options[positions[result]] if result in positions else fresh_options[result]
        options.setdefault(deps,(rule,a,b,t,u))

    for a in pool[:-1]:
        for result, rule, t, u in eliminations(a):
            record(result,rule,a,None,t,u)
        for _,term in bits(old_terms & ~a):
            record(a | term,'weak',a,None,-1,-1)
        for b in pool[:-1]:
            for rule_results in (cuts(a,b), introductions(a,b)):
                for result, rule, t, u in rule_results:
                    record(result,rule,a,b,t,u)
            if a != b and a & b == a:
                record(b,'weak',a,None,-1,-1)
    print('Fresh one-step lines',len(fresh_options),flush=True)

    useful = []
    for new, proof in fresh_options.items():
        outs = defaultdict(dict)

        def add_out(result,rule,a,b,t,u):
            if result not in positions or result in (a,b):
                return
            old = a if b == new else b
            req = 1 << positions[old] if old is not None else 0
            outs[positions[result]].setdefault(req,(rule,a,b,t,u))

        for result, rule, t, u in eliminations(new):
            add_out(result,rule,new,None,t,u)
        for old in pool[:-1]:
            if new & old == new:
                add_out(old,'weak',new,None,-1,-1)
            for a,b in ((new,old),(old,new)):
                for rule_results in (cuts(a,b),introductions(a,b)):
                    for result, rule, t, u in rule_results:
                        add_out(result,rule,a,b,t,u)
        if outs:
            useful.append((new,proof,outs))
    print('Fresh one-step lines that can support an old line',len(useful),flush=True)

    def close(allowed, present, extra):
        while True:
            before = present
            for j, tag in bits(allowed & ~present):
                if any(req & ~present == 0 for req in old_options[j]) or \
                   any(req & ~present == 0 for req in extra.get(j,())):
                    present |= tag
            if present == before or present & empty:
                return present

    def rebuild(allowed, new, proof, outs):
        witnesses={l:('ax',None,None,-1,-1) for l in pool[:22]}
        present = axioms
        while not present & empty:
            if new not in witnesses:
                next_proof = next((why for req,why in proof.items() if req & ~present == 0),None)
                if next_proof is not None:
                    witnesses[new] = next_proof
            for j,tag in bits(allowed & ~present):
                established = next((why for req,why in old_options[j].items() if req & ~present == 0),None)
                if established is None and new in witnesses:
                    established = next((why for req,why in outs.get(j,{}).items() if req & ~present == 0),None)
                if established is not None:
                    witnesses[pool[j]] = established
                    present |= tag
        return witnesses

    trials = 0
    for drop1,drop2 in combinations(range(22,50),2):
        allowed = all_old ^ (1 << drop1) ^ (1 << drop2)
        present = close(allowed, axioms, {})
        for new,proof,outs in useful:
            if not any(req & ~present == 0 for req in proof):
                continue
            new_outputs = [j for j,opts in outs.items() if (allowed & ~present) >> j & 1
                           and any(req & ~present == 0 for req in opts)]
            if not new_outputs:
                continue
            trials += 1
            if close(allowed, present, outs) & empty:
                witnesses = rebuild(allowed,new,proof,outs)
                if emit_if_short(witnesses,f'one new line for old lines {drop1+1},{drop2+1}'):
                    return True
    print('One-new-line closures actually tested',trials,flush=True)
    return False


if __name__ == '__main__':
    started = monotonic()
    peer = parse()
    print('Peer validated, 51 lines, 22 axioms',flush=True)
    found = old_delete(peer) or projection_replay(peer) or rethread_one(peer)
    print('Found:',found,'seconds:',round(monotonic()-started,3),flush=True)
