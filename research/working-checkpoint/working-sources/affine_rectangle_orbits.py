"""Enumerate the affine equivalence classes of large maximal zero rectangles."""
from collections import Counter
from itertools import combinations,product
import json
from pathlib import Path

root=Path(".pnp-local/tmp")
ones=json.loads((root/"matrix-10025.json").read_text())
n,m=25,30
cols=[tuple(p for p,a in enumerate(ones) if a>>l&1) for l in range(m)]
pair_to_line={tuple(sorted(pair)):l for l,ps in enumerate(cols) for pair in combinations(ps,2)}
assert len(pair_to_line)==n*(n-1)//2
permutations=[]
for a,b,c,d in product(range(5),repeat=4):
    if (a*d-b*c)%5==0:
        continue
    for u,v in product(range(5),repeat=2):
        image=[5*((a*x+b*y+u)%5)+((c*x+d*y+v)%5) for x,y in product(range(5),repeat=2)]
        cs=[]
        for first,second,*_ in cols:
            cs.append(pair_to_line[tuple(sorted((image[first],image[second])))])
        permutations.append([1<<j for j in cs])
assert len(permutations)==12000
full=(1<<m)-1
zeros=[full^v for v in ones]
masks={full}
for v in zeros:
    masks.update({v&y for y in masks})
weights=Counter()
large={}
for digit in masks:
    if not digit:
        continue
    support=sum(1<<p for p,v in enumerate(zeros) if v&digit==digit)
    area=bin(support).count("1")*bin(digit).count("1")
    if area:
        weights[area]+=1
    if area>=40:
        large[digit]=(area,support)
print("Rectangles by large area",sorted((a,u) for a,u in weights.items() if a>=40),flush=True)
reps=[]
while large:
    mask=next(iter(large))
    area,support=large[mask]
    bits=[i for i in range(m) if mask>>i&1]
    orbit={sum(perm[j] for j in bits) for perm in permutations}
    assert orbit.issubset(large.keys())
    representative=min(orbit)
    reps.append((area,large[representative][1],representative,len(orbit)))
    for member in orbit:
        del large[member]
reps.sort(reverse=True)
(root/"affine-large-rectangle-orbits.json").write_text(json.dumps(reps)+"\n")
print("Orbits",len(reps),"areas",dict(Counter(a for a,_,_,_ in reps)),flush=True)
