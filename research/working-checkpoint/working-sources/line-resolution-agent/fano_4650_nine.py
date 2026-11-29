"""One exact 9-gate suffix instance for L-meta-4650.

All fixed gates use point stars outside line 7 or the two off-7 OR pairs
of points 1 and 3. Only bits already covered by their fixed aggregate are
projected out. A SAT answer is replayed on the unprojected Desk rule.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess


WORKSPACE = Path(__file__).resolve().parents[3]
DESK = WORKSPACE / '.pnp-local/runs/L-meta-4650.json'
SCRATCH = Path(__file__).resolve().parent
GOAL = (1 << 21) - 1
ORDINARY = (1 << 60) - 1
UNMARKED = (1 << 58) - 1


def read_columns():
    statement = json.loads(DESK.read_text())['gap']['statement']
    stock = statement[statement.index('[(2594090'):statement.index('];')]
    words = list(map(int, re.findall(r'\((\d+) : ℕ\)', stock)))
    assert len(words) == 14
    return words


def meet(x, y):
    return ((x & y) & ORDINARY) | (((x & (y << 2)) | ((x << 2) & y)) & (3 << 60))


def append(gates, words, op, a, b):
    assert 0 <= a < len(words) and 0 <= b < len(words) and a != b
    assert op == 'or' or gates
    gates.append((op, a, b))
    words.append(words[a] | words[b] if op == 'or' else meet(words[a], words[b]))
    return len(words) - 1


def fixed_prefix(columns):
    gates, words = [], list(columns)

    def add(op, a, b):
        return append(gates, words, op, a, b)

    def neighbors(p):
        return [7 + j for j in range(7) if (p - j) % 7 in (0, 1, 3)]

    assert [i for i in range(7) if 7 in neighbors(i)] == [0, 1, 3]
    stars = []
    for p in (2, 4, 5, 6):
        a, b, c = neighbors(p)
        stars.append(add('and', p, add('or', add('or', a, b), c)))
    aggregate = stars[0]
    for s in stars[1:]:
        aggregate = add('or', aggregate, s)
    assert len(gates) == 15 and words[aggregate].bit_count() == 12
    assert words[aggregate] & ~GOAL == 0 and words[aggregate] & 1 == 0

    seeds = []
    for p in (1, 3):
        a, b = (v for v in neighbors(p) if v != 7)
        seeds.append(add('or', a, b))
    assert len(gates) == 17 and not any(w & 1 for w in words[14:])
    return gates, words, aggregate, seeds


def bv(value, width):
    return f'(_ bv{value} {width})'


def bit(name, i):
    return f'((_ extract {i} {i}) {name})'


def on(name, i):
    return f'(= {bit(name, i)} #b1)'


def conj(*terms):
    return '(and ' + ' '.join(terms) + ')'


def disj(*terms):
    return '(or ' + ' '.join(terms) + ')' if terms else 'false'


def not_(term):
    return f'(not {term})'


def smt_formula(words, aggregate, seeds, seconds):
    budget = 9
    cared = [row for row in range(62) if not words[aggregate] >> row & 1]
    assert len(cared) == 50 and cared[0] == 0 and cared[-4:] == [58, 59, 60, 61]
    width = len(cared)
    normal = width - 4

    def project(word):
        return sum(((word >> row) & 1) << i for i, row in enumerate(cared))

    sources = {}
    for index, w in enumerate(words):
        q = project(w)
        if q & ((1 << normal) - 1):
            sources.setdefault(q, index)
        else:
            assert q == 0
    indices = list(sources.values())
    assert all(s in indices for s in seeds)
    stock = len(sources)
    selector_width = (stock + budget).bit_length()
    names = [bv(q, width) for q in sources]
    wants = []
    users = [[] for _ in range(budget)]
    seed_uses = [[] for _ in seeds]
    active_ands, crosses, merges_left, merges_right = [], [], [], []
    commands = ['(set-logic QF_BV)', f'(set-option :timeout {1000 * seconds})',
                '(set-option :sat.random_seed 4650)']

    def declare(name, sort):
        commands.append(f'(declare-fun {name} () {sort})')

    def require(term):
        commands.append(f'(assert {term})')

    def reads(a, b, j):
        index = bv(j, selector_width)
        return disj(f'(= {a} {index})', f'(= {b} {index})')

    def ordinary(name):
        return f'((_ extract {normal - 1} 0) {name})'

    def prod(x, y):
        def linear(high, low):
            return f'(bvor (bvand {bit(x, high)} {bit(y, low)}) (bvand {bit(x, low)} {bit(y, high)}))'
        one = linear(width - 2, width - 4)
        two = linear(width - 1, width - 3)
        return f'(concat {two} (concat {one} ((_ extract {width - 3} 0) (bvand {x} {y}))))'

    for i in range(budget):
        a, b, op, live = f'a{i}', f'b{i}', f'o{i}', f'l{i}'
        x, y, z = f'x{i}', f'y{i}', f'w{i}'
        wants.extend((a, b, op))
        for selector in (a, b):
            declare(selector, f'(_ BitVec {selector_width})')
        for value in (x, y, z):
            declare(value, f'(_ BitVec {width})')
        declare(op, 'Bool')
        declare(live, 'Bool')
        require(f'(bvult {a} {b})')
        require(f'(bvult {b} {bv(stock + i, selector_width)})')

        for j, name in enumerate(names):
            address = bv(j, selector_width)
            require(f'(=> (= {a} {address}) (= {x} {name}))')
            require(f'(=> (= {b} {address}) (= {y} {name}))')
            if j >= stock:
                users[j - stock].append((i, reads(a, b, j)))
        for j, seed in enumerate(seeds):
            seed_uses[j].append(reads(a, b, indices.index(seed)))
        require(f'(= {z} (ite {op} (bvor {x} {y}) {prod(x, y)}))')
        require(not_(f'(= {ordinary(z)} {bv(0, normal)})'))
        for name in names:
            require(not_(f'(= {ordinary(z)} {ordinary(name)})'))
        if i > 0:
            require(disj(reads(a, b, stock + i - 1), f'(bvult {ordinary(names[-1])} {ordinary(z)})'))

        active = conj(not_(op), on(z, 0))
        active_ands.append(f'(ite {active} {bv(1, 4)} {bv(0, 4)})')
        p, n = width - 4, width - 3
        crosses.append(conj(live, active, not_(on(z, p)), not_(on(z, n)),
                            disj(on(x, p), on(y, p)), disj(on(x, n), on(y, n))))
        merges_left.append(conj(live, active, not_(on(x, n)), not_(on(y, n))))
        merges_right.append(conj(live, active, not_(on(x, p)), not_(on(y, p))))
        names.append(z)

    for i, options in enumerate(users):
        if i + 1 < budget:
            require(disj(*(r for _, r in options)))
            active_reader = disj(*(conj(f'l{j}', r) for j, r in options))
            require(f'(= l{i} {conj(on(f"w{i}", 0), active_reader)})')
        else:
            require(f'l{i}')
    for options in seed_uses:
        require(disj(*options))
    require(f'(= {names[-1]} {bv(project(GOAL), width)})')
    require('(bvuge (bvadd ' + ' '.join(active_ands) + f') {bv(3, 4)})')
    for condition in (crosses, merges_left, merges_right):
        require(disj(*condition))
    commands += ['(check-sat)', '(get-value (' + ' '.join(wants) + '))']
    return '\n'.join(commands) + '\n', indices


def replay(columns, gates):
    decoded_gates, words = [], list(columns)
    for op, a, b in gates:
        append(decoded_gates, words, op, a, b)
    assert len(decoded_gates) <= 27 and decoded_gates[0][0] == 'or'
    assert GOAL in words[14:]
    assert words[-1] == GOAL and words[-1] >> 60 == 0
    assert sum(op == 'and' and bool(words[14 + i] & 1) for i, (op, _, _) in enumerate(gates)) >= 3
    return words[14:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds', type=int, default=210)
    parser.add_argument('--prepare-only', action='store_true')
    args = parser.parse_args()
    columns = read_columns()
    gates, words, aggregate, seeds = fixed_prefix(columns)
    formula, indices = smt_formula(words, aggregate, seeds, args.seconds)
    fname = SCRATCH / 'fano_4650_nine.smt2'
    fname.write_text(formula)
    print(f'fixed {len(gates)}, source words {len(indices)}, remaining 9 + final OR, SMT bytes {len(formula)}', flush=True)
    if args.prepare_only:
        return
    runner = ['/usr/bin/nice', '-n', '8', '/opt/homebrew/bin/z3', '-in', '-memory:700']
    try:
        proc = subprocess.run(runner, input=formula, text=True, capture_output=True, timeout=args.seconds + 12)
    except subprocess.TimeoutExpired as error:
        print('timeout', flush=True)
        (SCRATCH / 'fano_4650_nine.log').write_bytes((error.stdout or b'') + (error.stderr or b''))
        return
    result = proc.stdout + proc.stderr
    (SCRATCH / 'fano_4650_nine.log').write_text(result)
    verdict = proc.stdout.splitlines()[0] if proc.stdout else proc.stderr[:180]
    print(verdict, flush=True)
    if verdict != 'sat':
        return

    fields = dict(re.findall(r'\(([abo]\d+) (true|false|#b[01]+|#x[0-9a-f]+)\)', proc.stdout))

    def decode(name):
        value = fields[name]
        return int(value[2:], 2 if value[1] == 'b' else 16)

    for i in range(9):
        op = 'or' if fields[f'o{i}'] == 'true' else 'and'
        a, b = indices[decode(f'a{i}')], indices[decode(f'b{i}')]
        indices.append(append(gates, words, op, a, b))
    append(gates, words, 'or', aggregate, len(words) - 1)
    trace = replay(columns, gates)
    path = SCRATCH / 'L-meta-4650.nine.witness.json'
    path.write_text(json.dumps(dict(gates=gates, values=trace, output=40), indent=2) + '\n')
    print('verified', path, flush=True)


if __name__ == '__main__':
    main()
