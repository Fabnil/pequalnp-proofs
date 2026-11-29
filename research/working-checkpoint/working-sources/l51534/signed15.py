"""Search the tight 15-gate case with one NOT and a sole OR reader of input 2."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess


STAGE = Path(__file__).resolve().parent
EDGES = [(0, 3), (1, 4), (0, 5), (2, 5), (3, 5), (1, 6), (2, 6), (4, 6),
         (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]
POSITIVE = sorted((1 << a) | (1 << b) for a, b in EDGES)


def target(row):
    return any(row & edge == edge for edge in POSITIVE)


def sample():
    independent = {row for row in range(256) if not target(row)}
    maximal = sorted(row for row in independent
                     if all(row | (1 << i) == row or row | (1 << i) not in independent for i in range(8)))
    return sorted(set(POSITIVE + maximal + [0] + [1 << i for i in range(8)]))


def emit(rows, seconds):
    width = len(rows)
    stock = []
    readers = [[] for _ in range(14)]
    raw2 = []
    negative = []
    observed = []
    output = ['(set-logic QF_BV)', f'(set-option :timeout {seconds * 1000})']

    def bitvec(n, w=5):
        return f'(_ bv{n} {w})'

    def pack(spec):
        return bitvec(sum(int(spec(row)) << i for i, row in enumerate(rows)), width)

    def define(name, expression, width=width):
        output.append(f'(define-fun {name} () (_ BitVec {width}) {expression})')
        return name

    def assertion(expression):
        output.append(f'(assert {expression})')

    def reference(n):
        return f'(= {n[0]} {bitvec(n[1])})'

    def reader(name):
        output.append(f'(declare-fun {name} () (_ BitVec 5))')
        assertion(f'(bvult {name} {bitvec(len(stock))})')
        expression = stock[-1]
        for i in reversed(range(len(stock) - 1)):
            expression = f'(ite {reference((name, i))} {stock[i]} {expression})'
        return define(name.upper(), expression)

    def exactly_one(inputs):
        assertion(f'(or {" ".join(inputs)})')
        for x, y in combinations(inputs, 2):
            assertion(f'(or (not {x}) (not {y}))')

    for i in range(8):
        stock.append(pack(lambda row, i=i: bool(row & 1 << i)))
    previous = None
    for gate in range(15):
        a, b, op = f'a{gate}', f'b{gate}', f'op{gate}'
        x, y = reader(a), reader(b)
        output.append(f'(declare-fun {op} () (_ BitVec 2))')
        assertion(f'(bvult {op} {bitvec(3, 2)})')
        is_not = f'(= {op} {bitvec(2, 2)})'
        is_or = f'(= {op} {bitvec(1, 2)})'
        assertion(f'(ite {is_not} (= {a} {b}) (bvult {a} {b}))')
        neg_name, use_name = f'n{gate}', f'u{gate}'
        output.append(f'(define-fun {neg_name} () Bool {is_not})')
        output.append(f'(define-fun {use_name} () Bool (or {reference((a, 2))} {reference((b, 2))}))')
        assertion(f'(=> {use_name} {is_or})')
        negative.append(neg_name)
        raw2.append(use_name)
        key = define(f'key{gate}', f'(concat {a} {b} {op})', 12)
        if previous is not None:
            val = 8 + gate - 1
            assertion(f'(or {reference((a, val))} {reference((b, val))} (bvule {previous} {key}))')
        previous = key
        for earlier in range(gate):
            val = 8 + earlier
            readers[earlier].append(f'(or {reference((a, val))} {reference((b, val))})')
        observed.extend((a, b, op))
        stock.append(define(f'z{gate}', f'(ite {is_not} (bvnot {x}) (ite {is_or} (bvor {x} {y}) (bvand {x} {y})))'))
    exactly_one(negative)
    exactly_one(raw2)
    for events in readers:
        assertion(f'(or {" ".join(events)})')
    assertion(f'(= {stock[-1]} {pack(target)})')
    output.extend(['(check-sat)', f'(get-value ({" ".join(observed)}))'])
    return '\n'.join(output) + '\n'


def evaluate(gates, row):
    stack = [bool(row & 1 << i) for i in range(8)]
    for op, a, b in gates:
        stack.append((stack[a] and stack[b]) if op == 0 else ((stack[a] or stack[b]) if op == 1 else not stack[a]))
    return stack[-1]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--seconds', type=int, default=110)
    ap.add_argument('--all-rows', action='store_true')
    args = ap.parse_args()
    rows = list(range(256)) if args.all_rows else sample()
    path = STAGE / 'signed15.smt2'
    path.write_text(emit(rows, args.seconds))
    result = subprocess.run(['/usr/bin/nice', '-n', '8', '/opt/homebrew/bin/z3', '-memory:650', str(path)],
                            capture_output=True, text=True, timeout=args.seconds + 15)
    log = result.stdout + result.stderr
    (STAGE / 'signed15.log').write_text(log)
    verdict = log.splitlines()[0]
    print('rows', len(rows), verdict, flush=True)
    if verdict == 'sat':
        values = {name: int(bits, 2) for name, bits in re.findall(r'\(([a-z0-9]+) #b([01]+)\)', log)}
        gates = [(values[f'op{i}'], values[f'a{i}'], values[f'b{i}']) for i in range(15)]
        wrong = [r for r in range(256) if evaluate(gates, r) != target(r)]
        (STAGE / 'signed15-model.json').write_text(json.dumps({'gates': gates, 'mismatches': wrong}) + '\n')
        print('mismatches on 256 inputs', len(wrong), flush=True)


if __name__ == '__main__':
    main()
