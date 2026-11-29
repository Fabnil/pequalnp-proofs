"""Normalize two removed parallel lines, then list maximal zero rectangles."""
import json
from pathlib import Path
from itertools import product

root=Path('.pnp-local/tmp')
rows=json.loads((root/'matrix-10025.json').read_bytes())
full=(1<<30)-1
points=tuple(range(10,25))
zeros=[full^rows[p] for p in points]
cell_list=[(j,l) for j in range(15) for l in range(30) if zeros[j]>>l&1]
idx={pair:i for i,pair in enumerate(cell_list)}
assert len(idx)==360
boxes={}
for mask in range(1,1<<15):
    cols=full
    for j in range(15):
        if mask>>j&1:
            cols&=zeros[j]
    if not cols:
        continue
    rr=sum(1<<j for j,z in enumerate(zeros) if z&cols==cols)
    area=bin(rr).count('1')*bin(cols).count('1')
    if area>=36:
        cellmask=sum(1<<i for (j,l),i in idx.items() if rr>>j&1 and cols>>l&1)
        boxes[rr,cols]=area,cellmask
assert max(a for a,_ in boxes.values())==54
assert all(a<=50 or a==54 for a,_ in boxes.values())
# A cover of 360 cells by seven rectangles contains an area-54 rectangle.
# Maps of the form x'=x or 1-x and y'=u*y+v*x+w preserve the remaining rows.
perms=[]
for swap,u,v,w in product(range(2),range(1,5),range(5),range(5)):
    def transform(p):
        x,y=divmod(p,5)
        return 5*((1-x if swap else x)%5)+(u*y+v*x+w)%5
    perm=[points.index(transform(p)) for p in points]
    assert len(set(perm))==15
    perms.append(perm)
remaining={r for (r,_),(a,_) in boxes.items() if a==54}
anchors=[]
for anchor in sorted(remaining):
    if anchor not in remaining:
        continue
    orbit={sum(1<<perm[j] for j in range(15) if anchor>>j&1) for perm in perms}
    assert orbit<=remaining
    remaining-=orbit
    anchors.append(anchor)
entries=sorted(boxes.items(),key=lambda x:(-x[1][0],x[0]))
anchor_ids=[i for i,((r,_),(a,_)) in enumerate(entries) if a==54 and r in anchors]
with (root/'affine-restricted-7.txt').open('w') as f:
    print(len(entries),len(anchor_ids),*anchor_ids,file=f)
    for _,(a,m) in entries:
        print(a,*(str((m>>(64*j))&((1<<64)-1)) for j in range(6)),file=f)
print(len(entries),'maximal rectangles of area at least 36;',len(anchor_ids),'anchor orbits:',*anchor_ids,flush=True)
