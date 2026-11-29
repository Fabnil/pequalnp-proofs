"""Find a Res(2) proof in a pool around the verified 51-line proof."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


@lru_cache(maxsize=None)
def opp(term):
    return frozenset(1 << ((bit.bit_length() - 1) ^ 1) for bit in bits(term))


def seed_lines(source):
    lines = []
    pattern = r'\(([0-3]), ([0-2])\), (true|false)'
    for num, body in re.findall(r'^def l(\d+) : KLine V := (.*)$', source.read_text(), re.M):
        assert int(num) == len(lines)
        terms = []
        for term in re.findall(r'\{([^{}]*)\} : KTerm V', body):
            literals = re.findall(pattern, term)
            assert 1 <= len(literals) <= 2
            terms.append(sum(1 << (2 * (3 * int(p) + int(h)) + (sign == 'true'))
                             for p, h, sign in literals))
        lines.append(frozenset(terms))
    assert len(lines) == 51 and len(set(lines)) == 51 and not lines[-1]
    return lines


def steps(base, max_width=6):
    proof = defaultdict(set)
    for i, a in enumerate(base):
        for t in a:
            if len(opp(t)) == 2:
                for p in bits(t):
                    proof[(a - {t}) | {p}].add(('ae', (i,), (t, p)))
        for j, b in enumerate(base):
            for p in a:
                complement = opp(p)
                if complement <= b:
                    out = (a - {p}) | (b - complement)
                    if len(out) <= max_width:
                        proof[out].add(('cut', (i, j), (p,)))
                for q in b:
                    if len(opp(p | q)) <= 2:
                        out = (a - {p}) | (b - {q}) | {p | q}
                        if len(out) <= max_width:
                            proof[out].add(('ai', (i, j), (p, q)))
    return proof


def subsets(values):
    return [frozenset(s) for size in range(len(values) + 1) for s in combinations(values, size)]


def backward(out, bank, pivots):
    subs = subsets(sorted(out))
    for free in subs:
        if free != out and free in bank:
            yield ('wk', (bank[free],), ())
    for t in pivots:
        neg = opp(t)
        left = [(base, bank[base | {t}]) for base in subs if t not in base and base | {t} in bank]
        if not left:
            continue
        right = [(base, bank[base | neg]) for base in subs if not base & neg and base | neg in bank]
        for a, i in left:
            for b, j in right:
                if a | b == out:
                    yield ('cut', (i, j), (t,))
    for u in out:
        if len(opp(u)) == 1:
            for t in pivots:
                if t != u and t & u == u:
                    for rest in (out - {u}, out):
                        a = rest | {t}
                        if t not in rest and a in bank:
                            yield ('ae', (bank[a],), (t, u))
        choices = [*bits(u)]
        if len(choices) == 2:
            choices.append(u)
        for p in choices:
            for q in choices:
                if p | q != u or p > q:
                    continue
                left = [(a, bank[a | {p}]) for a in subs if p not in a and a | {p} in bank]
                right = [(b, bank[b | {q}]) for b in subs if q not in b and b | {q} in bank]
                for a, i in left:
                    for b, j in right:
                        if a | b | {u} == out:
                            yield ('ai', (i, j), (p, q))


def make_pool(seed):
    derived = steps(seed)
    present = set(seed)
    lines = [*seed, *sorted((d for d in derived if d not in present), key=lambda d: (len(d), sorted(d)))]
    ids = {line: i for i, line in enumerate(lines)}
    terms = sorted({t for line in lines for t in line})
    rules = {i: {rule for rule in backward(line, ids, terms) if i not in rule[1]}
             for i, line in enumerate(seed) if i >= 22}
    for i in range(22, 51):
        assert any(max(rule[1]) < i for rule in rules[i]), i
    auxiliaries = {j for options in rules.values() for _, deps, _ in options for j in deps if j >= 51}
    for j in auxiliaries:
        rules[j] = derived[lines[j]]
    return lines, rules


def solve(lines, rules, seconds, scratch, boolean=False):
    ids = sorted(rules)
    print('auxiliary lines', len(ids) - 29, 'rules', sum(map(len, rules.values())), flush=True)
    solver_logic = 'QF_FD' if boolean else 'QF_LIA'
    sort = '(_ BitVec 5)' if boolean else 'Int'
    commands = [f'(set-logic {solver_logic})', f'(set-option :timeout {seconds * 1000})']
    for i in ids:
        bound = f'(and (bvule (_ bv1 5) r{i}) (bvule r{i} (_ bv28 5)))' if boolean else f'(and (<= 1 r{i}) (<= r{i} 28))'
        commands.extend((f'(declare-fun a{i} () Bool)', f'(declare-fun r{i} () {sort})',
                         f'(assert (=> a{i} {bound}))'))
    for i in ids:
        choices = []
        for parents in sorted({tuple(sorted(set(r[1]))) for r in rules[i]}):
            hidden = [j for j in parents if j >= 22]
            less = 'bvult' if boolean else '<'
            conditions = ' '.join(f'a{j} ({less} r{j} r{i})' for j in hidden)
            choices.append(f'(and {conditions})' if hidden else 'true')
        commands.append(f"(assert (=> a{i} (or {' '.join(choices)})))")
    if boolean:
        commands.append(f"(assert ((_ at-most 28) {' '.join(f'a{i}' for i in ids)}))")
    else:
        commands.append(f"(assert (<= (+ {' '.join(f'(ite a{i} 1 0)' for i in ids)}) 28))")
    commands.extend(('(assert a50)', '(check-sat)',
                     f"(get-value ({' '.join(f'a{i} r{i}' for i in ids)}))"))
    scratch.write_text('\n'.join(commands) + '\n')
    run = subprocess.run(['/opt/homebrew/bin/z3', '-memory:450', str(scratch)],
                         capture_output=True, text=True, timeout=seconds + 5)
    status = run.stdout.splitlines()[0] if run.stdout else run.stderr.strip()[:180]
    print('solver', status, flush=True)
    if status != 'sat':
        return None
    values = dict(re.findall(r'\((\w+) (true|false|#x[0-9a-fA-F]+|#b[01]+|\d+)\)', run.stdout))
    rank = {i: 0 for i in range(22)}
    def rank_value(value):
        if value.startswith('#b'):
            return int(value[2:], 2)
        if value.startswith('#x'):
            return int(value[2:], 16)
        return int(value)
    rank.update({i: rank_value(values[f'r{i}']) for i in ids if values[f'a{i}'] == 'true'})
    proof, position = [], {}

    def emit(i):
        if i in position:
            return position[i]
        if i < 22:
            op, deps, terms = 'ax', (), ()
        else:
            op, deps, terms = next(rule for rule in sorted(rules[i])
                if all(j in rank and rank[j] < rank[i] for j in rule[1]))
        parents = [emit(j) for j in deps]
        position[i] = len(proof)
        proof.append({'line': sorted(lines[i]), 'rule': op, 'parents': parents, 'terms': list(terms)})
        return position[i]

    emit(50)
    assert len(proof) <= 50 and proof[-1]['line'] == []
    return proof


def main():
    source, seconds, output = Path(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3])
    seed = seed_lines(source)
    lines, rules = make_pool(seed)
    proof = solve(lines, rules, seconds, output.with_suffix('.smt2'))
    if proof is not None:
        output.write_text(json.dumps(proof, indent=2) + '\n')
        print('proof lines', len(proof), flush=True)


if __name__ == '__main__':
    main()
