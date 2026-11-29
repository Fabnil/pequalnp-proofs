from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys

from pair25014 import extract
from synthesize25014 import TARGET, clause_mask, circuit_value, coverage


def freeze(gates):
    supports = [1 << i for i in range(16)]
    products = []
    for op, a, b in gates:
        if op == "or":
            supports.append(supports[a] | supports[b])
        else:
            products.append((a, b))
            supports.append(0)
    needed = set()

    def descend(wire):
        if wire < 16 or wire in needed:
            return
        needed.add(wire)
        op, a, b = gates[wire-16]
        assert op == "or"
        descend(a)
        descend(b)

    for a, b in products[:3]:
        descend(a)
        descend(b)
    known = {s: k for k, s in enumerate(supports[:16])}
    prefix = []
    for wire in sorted(needed):
        _, a, b = gates[wire-16]
        known[supports[wire]] = 16 + len(prefix)
        prefix.append(("or", known[supports[a]], known[supports[b]]))
    return prefix, known


def run(source, out):
    original, output = json.loads(source.read_text())
    assert circuit_value(original, output) == TARGET
    fixed = extract(original)[:3]
    missing = TARGET & ~coverage(fixed)
    prefix, fixed_wires = freeze(original)
    assert len(prefix) == 15
    base = tuple(fixed_wires)
    base_set = set(base)

    @lru_cache(None)
    def mask(s):
        return clause_mask(s)

    def groups(a, b):
        v = mask(a) & mask(b)
        return v & missing if not (v & ~TARGET) else 0

    seed_groups = {}
    for a, b in combinations(base, 2):
        v = groups(a,b)
        if v:
            seed_groups[v] = (a,b)

    @lru_cache(None)
    def group_with_base(s):
        result = {}
        for t in base:
            v = groups(s,t)
            if v:
                result[v] = (s,t)
        return result

    def solutions(g):
        if missing in g:
            return [g[missing]]
        for a, b in combinations(g, 2):
            if a | b == missing:
                return [g[a],g[b]]
        return None

    def emit(ops, items):
        code = prefix.copy()
        w = fixed_wires.copy()
        for a,b,s in ops:
            w[s]=16+len(code)
            code.append(("or",w[a],w[b]))
        outs=[]
        for a,b in [*(f[1:] for f in fixed),*items]:
            outs.append(16+len(code))
            code.append(("and",w[a],w[b]))
        result=outs[0]
        for t in outs[1:]:
            code.append(("or",result,t))
            result=15+len(code)
        assert len(code) <= 26
        assert circuit_value(code,result) == TARGET
        out.write_text(json.dumps([code,result]))
        print("witness",len(code),ops,items,flush=True)

    if ans := solutions(seed_groups):
        emit([],ans)
        return
    singles={}
    for a,b in combinations(base,2):
        s=a|b
        if s not in base_set:
            singles[s]=(a,b)
    single_count=0
    pair_count=0
    for first, (a,b) in sorted(singles.items()):
        single_count+=1
        fg = seed_groups | group_with_base(first)
        first_step=(a,b,first)
        if ans := solutions(fg):
            emit([first_step],ans)
            return
        # Independent new unions are checked once. The dependent case need not
        # be tried if its final support is already an independent union.
        seconds={v:ab for v,ab in singles.items() if v>first}
        for seed in base:
            second=seed|first
            if second!=first and second not in base_set and second not in singles:
                seconds[second]=(first,seed)
        for second,(c,d) in seconds.items():
            pair_count+=1
            next_groups=fg | group_with_base(second)
            v=groups(first,second)
            if v:
                next_groups[v]=(first,second)
            if ans := solutions(next_groups):
                emit([first_step,(c,d,second)],ans)
                return
    print("no completion",single_count,"single unions",pair_count,
          "union pairs", "fixed seed residual",missing,flush=True)

if __name__ == "__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]))
