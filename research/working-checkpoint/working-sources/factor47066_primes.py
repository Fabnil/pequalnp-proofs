"""Bounded two-sided prime factoring for the L47066 table."""
from functools import cache
from itertools import combinations
from random import Random
import argparse, time

FULL = (1 << 64) - 1
INPUTS = tuple(sum(1<<i for i in range(64) if i>>k&1) for k in range(6))
TARGET = 4008241864 << 32 | 3941124232
UPPER = tuple(sum(1<<i for i in range(64) if i & k == k) for k in range(64))
N = len(INPUTS)
seed = Random(392185)
deadline = 0
allowed = 0

@cache
def dual(t):
    bits = f'{t ^ FULL:064b}'
    return int(bits[::-1],2)

@cache
def prime(t):
    todo = t
    values = []
    for v in sorted(range(64),key=lambda i: bin(i).count("1")):
        if (todo >> v) & 1:
            todo &= ~UPPER[v]
            values.append(v)
    return tuple(values)

def mk(op, a, b):
    if a == b:
        return a
    if a[0] == 'k':
        return b if a[1] != op else a
    if b[0] == 'k':
        return a if b[1] != op else b
    return (op,*sorted((a,b),key=str))

@cache
def gates(tree):
    if len(tree)==2:
        return frozenset()
    _, a, b = tree
    return gates(a)|gates(b)|{tree}

@cache
def evalfn(tree):
    if len(tree)==2:
        if tree[0] == 'k': return FULL if tree[1] else 0
        return INPUTS[tree[1]]
    op,a,b = tree
    return evalfn(a)|evalfn(b) if op else evalfn(a)&evalfn(b)

@cache
def exact_splits(t):
    groups = set()
    for invert in (False,True):
        word = dual(t) if invert else t
        p = prime(word)
        common = 63
        for m in p: common &= m
        for x in range(N):
            if common & 1 << x:
                left,right = UPPER[1<<x],0
                for m in p: right |= UPPER[m ^ (1<<x)]
                if invert: left,right = dual(left),dual(right)
                groups.add((int(invert),min(left,right),max(left,right)))
        if len(p) > 12:
            continue
        strata = [UPPER[m] for m in p]
        n = len(strata)
        all_sets = [0]*(1<<n)
        for i in range(1,1<<n):
            first = i & -i
            all_sets[i] = strata[first.bit_length()-1] | all_sets[i ^ first]
        span = (1<<n)-1
        for mask in range(1,(1<<n)//2):
            left,right = all_sets[mask],all_sets[span ^ mask]
            if invert: left,right = dual(left),dual(right)
            groups.add((int(not invert), min(left,right),max(left,right)))
    return tuple(groups)

def cover_factors(t):
    # A one-pivot Shannon formula, allowing either polar form of the residual.
    for invert in (False,True):
        word = dual(t) if invert else t
        monomials = prime(word)
        for x in range(N):
            bit=1<<x
            low = high = residual = 0
            for m in monomials:
                high |= UPPER[m & ~bit]
                if m & bit:
                    residual |= UPPER[m & ~bit]
                else:
                    low |= UPPER[m]
            if low == high:
                continue
            for other in {residual,high}:
                ys=(low,UPPER[bit],other)
                if invert: ys=tuple(map(dual,ys))
                yield int(not invert),ys

@cache
def variants(t, depth):
    if t in INPUTS:
        return (('v',INPUTS.index(t)),)
    if t in (0,FULL):
        return (('k',int(t==FULL)),)
    if depth==0 or time.monotonic()>deadline:
        return ()
    proposals = set()
    for op,a,b in exact_splits(t):
        for aa in variants(a,depth-1):
            for bb in variants(b,depth-1):
                tree=mk(op,aa,bb)
                proposals.add(tree)
    if depth>=2:
        for op, (a,x,b) in cover_factors(t):
            z=variants(x,0)
            if not z: continue
            for aa in variants(a,depth-1):
                for bb in variants(b,depth-2):
                    tree=mk(op,aa,mk(1-op,z[0],bb))
                    proposals.add(tree)
    if not proposals:
        return ()
    best = min(map(lambda x:len(gates(x)),proposals))
    return tuple(sorted((p for p in proposals if len(gates(p))<=best+1),key=lambda p:(len(gates(p)),str(p)))[:allowed])

def output(tree, desc):
    assert evalfn(tree) == TARGET
    ids = {('v',i):i for i in range(N)}
    report = []
    def number(c):
        if c not in ids:
            op,l,r=c
            i,j=number(l),number(r)
            ids[c]=N+len(report)
            report.append(('or' if op else 'and',i,j))
        return ids[c]
    out=number(tree)
    print(desc, len(report), report,out,flush=True)
    return len(report)

def expr(word,a,b,c,d,op,x,y):
    ops = [mk(op,a,mk(1-op,x,b)),mk(1-op,y,mk(op,c,mk(1-op,x,d)))]
    yield mk(op,*ops)
    ops = [mk(op,a,mk(1-op,y,c)),mk(1-op,x,mk(op,b,mk(1-op,y,d)))]
    yield mk(op,*ops)
    xy=mk(1-op,x,y)
    yield mk(op,mk(op,a,mk(1-op,xy,d)),mk(op,mk(1-op,x,b),mk(1-op,y,c)))

def residuals():
    # The two pivots define four sections. Require only uncovered rows of each section.
    for x,y in combinations(range(N),2):
        keep = 63^(1<<x)^(1<<y)
        s = tuple(i for i in range(64) if not i&~keep)
        small = [0, 1]
        for n in range(4):
            small = [l | (h << (1 << n)) for l in small for h in small if l & h == l]
        words = set(sum(((z>>s.index(i&keep))&1)<<i for i in range(64)) for z in small)
        def fix(t,k):
            return sum(((t >> ((i&keep)|k))&1)<<i for i in range(64))
        def fits(required, feasible):
            return sorted(t for t in words if (t&required)==required and t&feasible==t)
        for invert in (False,True):
            word = dual(TARGET) if invert else TARGET
            low,b,c,high = tuple(fix(word,k) for k in (0,1<<x,1<<y,(1<<x)|(1<<y)))
            raw = [ [low], fits(b & ~low,b), fits(c&~low,c), fits(high & ~(b|c),high) ]
            for j in range(len(raw)):
                raw[j]=[dual(w) if invert else w for w in raw[j]]
            yield x,y,invert,raw,(b,c,high)
            if time.monotonic()>deadline:
                return

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=15)
    args=ap.parse_args()
    deadline=time.monotonic()+args.seconds
    allowed=3
    # Direct hand factorization using two-variable selector ab.
    a,b,c,d,e,f = (('v',i) for i in range(N))
    g=mk(1,e,f)
    A=mk(1,mk(0,c,e),mk(0,d,g))
    B=mk(1,mk(0,c,mk(1,d,g)),mk(0,d,mk(0,e,f)))
    best=output(mk(0,mk(1,a,b),mk(0,mk(1,a,B),mk(1,b,A))),'prime ab baseline')
    from itertools import product
    for x,y,invert,raw,extra in residuals():
        va, vb, vc, vd = [sorted([t for w in arr for t in variants(w,4)],key=lambda t:len(gates(t))) for arr in raw]
        op=int(not invert)
        for fa,fb,fc,fd in product(va,vb,vc,vd):
            for tree in expr(TARGET,fa,fb,fc,fd,op,('v',x),('v',y)):
                if len(gates(tree)) < best and evalfn(tree)==TARGET:
                    best=output(tree,f'residual pivots {x},{y},dual={invert}')
            if time.monotonic()>deadline:
                break
        if time.monotonic()>deadline:
            break
        print('pivots complete',x,y,invert,[len(z) for z in raw],flush=True)
    print('final',best,'elapsed',round(args.seconds + time.monotonic()-deadline,2),flush=True)
