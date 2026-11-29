"""Exact bounded AND/OR synthesis on the 24 care assignments of Desk L-meta-54243."""
from itertools import combinations
from pathlib import Path
from time import monotonic
import json
import subprocess
import sys

TARGET = 294523
ROWS = [(u, 4+v) for u in range(4) for v in range(6)]
WANT = [bool(TARGET >> k & 1) for k in range(24)]
REQUIRED_ROWS = [i for i in range(4) if any(WANT[6*i+v] and not WANT[6*j+v]
                                            for j in range(4) for v in range(6))]
REQUIRED_COLS = [4+i for i in range(6) if any(WANT[6*u+i] and not WANT[6*u+j]
                                              for j in range(6) for u in range(4))]
REQUIRED = REQUIRED_ROWS + REQUIRED_COLS
assert REQUIRED == [0,1,2,4,5,6,7,8,9]
DIR = Path(__file__).parent


def neg(lit):
    return not lit if isinstance(lit, bool) else -lit


class Cnf:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        if any(x is True for x in literals):
            return
        self.clauses.append([x for x in literals if x is not False])

    def exactly_one(self, choices):
        self.add(*choices)
        for p, q in combinations(choices, 2):
            self.add(-p,-q)

    def conjunction(self, p, q):
        r = self.var()
        self.add(-r,p)
        self.add(-r,q)
        self.add(r,neg(p),neg(q))
        return r

    def read(self, sources, selectors):
        col = [self.var() for _ in ROWS]
        for i, choose in selectors.items():
            for raw, copied in zip(sources[i],col):
                self.add(-choose,neg(raw),copied)
                self.add(-choose,raw,-copied)
        return col

    def write(self, path):
        with path.open('w') as stream:
            print('p cnf',self.variables,len(self.clauses),file=stream)
            for row in self.clauses:
                print(*row,0,file=stream)


def build():
    sat = Cnf()
    ninth = sat.var()
    stock = [[i in row for row in ROWS] for i in range(10)]
    gates = []
    readers = [[] for _ in range(19)]
    for j in range(9):
        wire = 10+j
        inactive = -ninth if j == 8 else False
        left = {i:sat.var() for i in range(wire-1)}
        right = {i:sat.var() for i in range(1,wire)}
        is_or = sat.var()
        gate = [sat.var() for _ in ROWS]
        for options in (left,right):
            sat.exactly_one(list(options.values()))
            for i, choice in options.items():
                readers[i].append(choice if j < 8 else sat.conjunction(ninth,choice))
        for a, ap in left.items():
            for b, bp in right.items():
                if a >= b:
                    sat.add(-ap,-bp)
        if j:
            # A topological order greedily choosing smallest available maximum operand exists.
            for a, ap in gates[-1][1].items():
                for b, bp in right.items():
                    if a > b:
                        sat.add(-ap,-bp)
        lhs, rhs = sat.read(stock,left), sat.read(stock,right)
        wants_left, wants_right = [], []
        for a, b, g, wanted in zip(lhs,rhs,gate,WANT):
            sat.add(-is_or,-a,g)
            sat.add(-is_or,-b,g)
            sat.add(-is_or,a,b,-g)
            sat.add(is_or,a,-g)
            sat.add(is_or,b,-g)
            sat.add(is_or,-a,-b,g)
            wants_left.append(sat.conjunction(a,-b))
            wants_right.append(sat.conjunction(-a,b))
            if j == 7:
                sat.add(ninth,g if wanted else -g)
            if j == 8:
                sat.add(-ninth,g if wanted else -g)
        # A shortest witness has no constant gate or operand subsumption on the care set.
        sat.add(inactive,*gate)
        sat.add(inactive,*[-g for g in gate])
        sat.add(inactive,*wants_left)
        sat.add(inactive,*wants_right)
        stock.append(gate)
        gates.append((left,right,is_or))

    for i in REQUIRED + list(range(10,17)):
        sat.add(*readers[i])
    sat.add(-ninth,*readers[17])
    for reader in readers[3]:
        sat.add(ninth,-reader)
    repeat = [sat.var() for _ in range(18)]
    for i, flag in enumerate(repeat):
        sat.add(ninth,-flag)
        for a,b in combinations(readers[i],2):
            sat.add(-a,-b,flag)
        for used in readers[3]:
            sat.add(-used,-flag)
    for a,b in combinations(repeat,2):
        sat.add(-a,-b)
    return sat, gates, ninth


def check(gates):
    assert len(gates) <= 9
    for (p,l), wanted in zip(ROWS,WANT):
        values=[v in (p,l) for v in range(10)]
        for op,a,b in gates:
            assert 0 <= a < b < len(values)
            values.append((values[a] | values[b]) if op == 'or' else (values[a] & values[b]))
        assert values[-1] == wanted,(p,l,values[-1],wanted)


def main():
    started = monotonic()
    sat, gates, ninth = build()
    path = DIR/'L54243-exact.cnf'
    sat.write(path)
    print('CNF',sat.variables,len(sat.clauses),'essential',REQUIRED,flush=True)
    cadical = Path('.pnp-local/lean-4.36.0-darwin_aarch64/bin/cadical')
    bound = int(sys.argv[1]) if len(sys.argv)>1 else 105
    res = subprocess.run([str(cadical),'-t',str(bound),str(path)],capture_output=True,text=True,check=False)
    (DIR/'L54243-exact.sat.log').write_text(res.stdout+res.stderr)
    print('Solver status',res.returncode, 'seconds',round(monotonic()-started,3),flush=True)
    if res.returncode != 10:
        return
    assignment = {int(word) for line in res.stdout.splitlines() if line.startswith('v ')
                  for word in line[2:].split()}
    witness = []
    for left,right,either in gates[:9 if ninth in assignment else 8]:
        a = next(i for i, selector in left.items() if selector in assignment)
        b = next(i for i, selector in right.items() if selector in assignment)
        witness.append(('or' if either in assignment else 'and',a,b))
    check(witness)
    data={'mask':TARGET,'gates':witness,'output':9+len(witness)}
    (DIR/'L54243-exact.witness.json').write_text(json.dumps(data)+'\n')
    print('VERIFIED',data,flush=True)


if __name__ == '__main__':
    main()
