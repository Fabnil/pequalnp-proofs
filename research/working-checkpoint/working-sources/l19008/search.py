"""Numerical search for the disjoint dirty terms in L-meta-19008."""
import argparse
from pathlib import Path
import subprocess


ROOTS = [2147418115, 663661903884, 34144976944, 728266375360, 21653750532,
         103293914128, 26322415680, 344922804352, 414195942664, 581968119809,
         1065151898146]
LOW = (1 << 40) - 1
NEGATIVE = LOW ^ 65535
TAG_A, TAG_B = 1 << 40, 1 << 41
TAGS = TAG_A | TAG_B
WANT = 65535 | TAG_A
STAGE = Path(__file__).resolve().parent


def bv(value, width=42):
    return f'(_ bv{value} {width})'


def generate(terms, seconds):
    source = ['(set-logic QF_BV)', f'(set-option :timeout {1000 * seconds})']

    def put(expr):
        source.append(f'(assert {expr})')

    def variable(name, width):
        source.append(f'(declare-fun {name} () (_ BitVec {width}))')
        return name

    def named(name, body):
        source.append(f'(define-fun {name} () (_ BitVec 42) {body})')
        return name

    def reader(name, stock):
        var = variable(name, 5)
        put(f'(bvult {var} {bv(len(stock), 5)})')
        value = stock[-1]
        for i in reversed(range(len(stock) - 1)):
            value = f'(ite (= {var} {bv(i, 5)}) {stock[i]} {value})'
        return named(name.upper(), value)

    stages = 22 - 2 * terms
    p = variable('p', 5)
    put(f'(bvult {p} {bv(stages - 1, 5)})')
    da, db = variable('da', 42), variable('db', 42)
    for word in (da, db):
        put(f'(not (= (bvand {word} {bv(NEGATIVE)}) {bv(0)}))')
    put(f'(= (bvand da db {bv(NEGATIVE)}) {bv(0)})')
    put('(bvult da db)')
    stock = [bv(v) for v in ROOTS]
    selectors = [p, da, db]
    for stage in range(stages):
        left, right = f'a{stage}', f'b{stage}'
        a, b = reader(left, stock), reader(right, stock)
        selectors.extend([left, right])
        put(f'(bvule {left} {right})')
        is_a = f'(= p {bv(stage, 5)})'
        is_b = f'(= (bvadd p {bv(1, 5)}) {bv(stage, 5)})'
        pure = f'(bvule (bvor {a} {b}) {bv(LOW)})'
        put(f'(=> {is_a} (and {pure} (= da (bvand {a} {b}))))')
        put(f'(=> {is_b} (and {pure} (= db (bvand {a} {b}))))')
        value = (f'(ite {is_a} (bvor da {bv(TAG_A)}) '
                 f'(ite {is_b} (bvor db {bv(TAG_B)}) (bvor {a} {b})))')
        stock.append(named(f'w{stage}', value))
    outputs = []
    for term in range(terms):
        left, right = f'x{term}', f'y{term}'
        a, b = reader(left, stock), reader(right, stock)
        selectors.extend([left, right])
        put(f'(bvule {left} {right})')
        mark = f'(ite (= (bvand (bvor {a} {b}) {bv(TAGS)}) {bv(TAGS)}) {bv(TAG_A)} {bv(0)})'
        value = named(f'z{term}', f'(bvor (bvand {a} {b} {bv(LOW)}) {mark})')
        put(f'(= (bvand {value} {bv(NEGATIVE)}) {bv(0)})')
        if outputs:
            put(f'(bvule {outputs[-1]} {value})')
        outputs.append(value)
    put(f'(= (bvor {" ".join(outputs)}) {bv(WANT)})')
    source.extend(['(check-sat)', f'(get-value ({" ".join(selectors)}))'])
    return '\n'.join(source) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terms', type=int, choices=range(2, 10))
    parser.add_argument('--seconds', type=int, default=70)
    args = parser.parse_args()
    model = STAGE / f'q{args.terms}.smt2'
    model.write_text(generate(args.terms, args.seconds))
    proc = subprocess.run(['/usr/bin/nice', '-n', '8', '/opt/homebrew/bin/z3', '-memory:600', str(model)],
                          capture_output=True, text=True, timeout=args.seconds + 15)
    report = proc.stdout + proc.stderr
    (STAGE / f'q{args.terms}.log').write_text(report)
    print(args.terms, 'terms:', report.splitlines()[0], flush=True)


if __name__ == '__main__':
    main()
