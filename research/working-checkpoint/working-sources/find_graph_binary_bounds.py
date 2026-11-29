"""Look for an exact one-NOT card via a lower bound on binary gates alone."""
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path('.pnp-local/tmp')
sys.path.insert(0, str(ROOT.resolve()))
from construct_graph_upper import exact_cover, evaluate, graph_mask, input_masks
import random

@lru_cache(None)
def symbols(terms):
    m = 0
    for t in terms:
        m |= t
    return tuple(p for p in range(8) if m >> p & 1)

@lru_cache(None)
def pin(terms, p, val):
    m = 1 << p
    adjusted = sorted({t & ~m for t in terms if val or not t & m})
    chosen = []
    for t in adjusted:
        if not any(a & t == a for a in chosen):
            chosen.append(t)
    return tuple(chosen)

@lru_cache(None)
def small_table(terms):
    variables = symbols(terms)
    compact = tuple(sum(1 << i for i,p in enumerate(variables) if t >> p & 1) for t in terms)
    masks = []
    for perm in permutations(range(len(variables))):
        mapped = [sum(1 << perm[i] for i in range(len(variables)) if t >> i & 1) for t in compact]
        masks.append(sum(1 << x for x in range(1 << core_width) if any(x&t==t for t in mapped)))
    return min(masks)

@lru_cache(None)
def needed(terms):
    used = symbols(terms)
    if len(used) <= 4:
        return frozenset({small_table(terms)})
    out = {small_table(terms)} if len(used) <= core_width else set()
    for p in used:
        for b in (0,1):
            out.update(needed(pin(terms,p,b)))
    return frozenset(out)

@lru_cache(None)
def lower(terms):
    used = symbols(terms)
    if not used:
        return 0, 1, ('vars',)
    best = (0,1,('vars',))
    if len(used) <= core_width:
        lb=costs[small_table(terms)]
        weight=1 if len(used)<=4 else max(3,(lb-4)**2+3)
        best=(lb,weight,('core',terms,used))
        if len(used)<=4:
            return best
    def add(value,size,tree):
        nonlocal best
        if (value,-size) > (best[0],-best[1]):
            best = value,size,tree
    for p in used:
        low,high = (pin(terms,p,b) for b in (0,1))
        a,b = lower(low),lower(high)
        if symbols(low): add(a[0]+1,a[1]+1,('one',p,0,a))
        if symbols(high): add(b[0]+1,b[1]+1,('one',p,1,b))
        if symbols(low) and symbols(high): add(min(a[0],b[0])+2,a[1]+b[1]+1,('two',p,a,b))
    return best


def bench():
    global costs
    board = json.loads(Path(sys.argv[1]).read_bytes())
    graphs = []
    for g in board['gaps']:
        if not g['offerable'] or g['kind']!='prove' or not g['title'].startswith('At fan-in two, one NOT gate saves nothing on edges '):
            continue
        if len(sys.argv)>4 and g['id'] not in sys.argv[4:]:
            continue
        edges = sorted({tuple(map(int,e)) for e in re.findall(r'(\d+)-(\d+)',g['title'])})
        if {v for e in edges for v in e} != set(range(8)):
            continue
        graph = tuple(sorted((1<<a) | (1<<b) for a,b in edges))
        graphs.append((g['id'],edges,graph))
    lookup = sorted(set().union(*(needed(terms) for _,_,terms in graphs)))
    checked = subprocess.run([str(ROOT/('five_input_binary_cost' if core_width==5 else 'four_input_binary_cost'))], input='\n'.join(map(str,lookup))+'\n',
                             text=True,capture_output=True,check=True).stdout
    costs = {int(fields[0]):int(fields[1]) for fields in (line.split() for line in checked.splitlines())}
    assert len(costs) == len(lookup)
    print('Graphs',len(graphs),'distinct small functions',len(costs),flush=True)
    rng = random.Random(465037)
    inp = input_masks(8)
    found = []
    for identifier,edges,terms in graphs:
        lb, depth, tree = lower(terms)
        gates,size = exact_cover(edges,lb+1,rng,75)
        if gates is None:
            continue
        print(identifier,'binary bound',lb,'monotone size',size,'tree size',depth,flush=True)
        if size <= lb+1:
            assert evaluate(gates,inp)[-1] == graph_mask(edges, inp)
            found.append(dict(id=identifier,edges=edges,binary=lb,circuit=gates,plan=(lb,depth,tree)))
            Path(sys.argv[2]).write_text(json.dumps(found,indent=2)+'\n')
    print('Exact candidates',len(found),flush=True)

if __name__=='__main__':
    costs = {}
    core_width=int(sys.argv[3])
    bench()
