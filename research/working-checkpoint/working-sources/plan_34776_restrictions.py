"""Search for a cofactor proof of an eight-input binary-gate lower bound."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

EDGES = [(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(5,6),(0,7),(1,7),(3,7),(4,7)]
BASE = tuple(sum(1 << i for i in e) for e in EDGES)

@lru_cache(None)
def minimal_terms(terms):
    result = []
    for m in sorted(set(terms)):
        if not any(t & m == t for t in result):
            result.append(m)
    return tuple(result)

@lru_cache(None)
def restrict(terms, bit, value):
    return minimal_terms(tuple(t & ~bit for t in terms if value or not t & bit))

@lru_cache(None)
def active(terms):
    mask = 0
    for t in terms:
        mask |= t
    return [p for p in range(8) if mask >> p & 1]

@lru_cache(None)
def upper(terms):
    if not terms or terms[0] == 0:
        return 0
    # Construct a formula by grouping all terms containing each chosen input.
    k = sum(bin(t).count("1") for t in terms)-1
    for p in active(terms):
        b = 1 << p
        if b in terms:
            k = min(k, 1 + upper(restrict(terms, b, 0)))
        else:
            with_p = tuple(t ^ b for t in terms if t & b)
            without = restrict(terms,b,0)
            k = min(k, 1 + upper(with_p) + (1+upper(without) if without else 0))
    return k

@lru_cache(None)
def lower(terms, width):
    arr = active(terms)
    if not arr:
        return 0, ('zero',)
    if len(arr) <= width:
        return upper(terms), ('core',terms,upper(terms),arr)
    result=(0,('zero',))
    for p in arr:
        z=restrict(terms,1<<p,0)
        o=restrict(terms,1<<p,1)
        a=lower(z,width)
        b=lower(o,width)
        for c,v,s in ((z,a,0),(o,b,1)):
            if active(c) and v[0]+1>result[0]:
                result = v[0]+1,('one',p,s,v)
        if active(z) and active(o) and min(a[0],b[0])+2>result[0]:
            result = min(a[0],b[0])+2,('two',p,a,b)
    return result

def describe(tree,space=''):
    n,body=tree
    print(space,n,body[:4] if body[0]=='core' else body[:2])
    if body[0]=='one':
        print(space,'pin',body[2])
        describe(body[3],space+'  ')
    elif body[0]=='two':
        for branch in body[2:]:
            describe(branch,space+'  ')

if __name__=='__main__':
    for width in (3,4,5):
        tree=lower(BASE,width)
        print('Width',width)
        describe(tree)
        Path(f'.pnp-local/tmp/34776-restrictions-{width}.json').write_text(json.dumps(tree)+'\n')
    for a,b in combinations(range(8),2):
        co=restrict(restrict(BASE,1<<a,0),1<<b,0)
        if len(active(co))==6 and (k:=upper(co))>=11:
            print('6-input candidate',a,b,k,co)
