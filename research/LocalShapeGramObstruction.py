#!/usr/bin/env python3
"""An exact local-pattern obstruction. This does NOT construct a joint cover."""
from collections import Counter
from fractions import Fraction as F

M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
sizes = [(6,9),(10,4),(5,10),(10,5)]
counts = [9,1,3,1]
# multiplicity, 1 for point or 0 for line, point:line masks
proof = """
3 1 3665:807542988 811009:629213958 65827:684478484
3 1 3665:807542988 786469:696600834 110601:610802192
6 1 3665:807542988 811013:629213954 65827:684478484
7 1 3665:807542988 671781:562643210 7700649:138414096 23696387:67375624
1 1 3665:807542988 14554129:75628674 5578753:79768208 25690147:151802244
2 1 3665:807542988 4489857:155593218 208325:539041808 675843:613044488
1 1 3665:807542988 5267461:344533506 13637963:269090832 18874531:423907592
1 1 3665:807542988 1725989:8405002 110601:610802192 19398789:153436936
1 1 3665:807542988 5551117:67109394 9447489:271067540 9417:824251024 328451:683958788
1 0 6476:808977489 13172754:211030177 19292810:21004289
2 0 6744:807537857 8391046:269771057 24078336:100728833
3 0 6476:808977489 336402:549757061 6307976:289610273 25821192:220745859
2 0 224146:541073441 537348:548144643 10486360:404916293 21233940:135603267
2 0 224146:541073441 790790:546588417 18874712:404821061 13373456:76941443
1 0 224146:541073441 20990020:286859337 12603416:336730179 11290624:117590277
5 0 6744:807537857 8398854:353116465 2771072:50544937 21299584:173351425
9 0 6744:807537857 17049602:88352133 2687620:136596009 12731136:42606691
1 0 6476:808977489 268306:609617281 18944640:40157705 13262848:126357539
1 0 6476:808977489 4335626:88605873 21364760:205587651 11094668:18465
1 0 6744:807537857 25493522:202678405 18880516:337921353 20866:810701569 21635072:118035587
1 0 6476:808977489 339970:616858257 11010322:143003941 21234048:173351427 147974:562618409
1 0 6744:807537857 25166034:403747201 155654:629711137 2629952:44111621 4522004:211101761
"""
def bits(x):
    return [i for i in range(x.bit_length()) if x>>i & 1]

def wt(x):
    return len(bits(x))

def projection_sq(vectors,target):
    """Squared norm of the projection over the rationals, also for redundant lists."""
    basis=[]
    for data in vectors:
        v=list(map(F,data))
        for u,q in basis:
            t=sum(a*b for a,b in zip(u,v))/q
            v=[b-t*a for a,b in zip(u,v)]
        q=sum(a*a for a in v)
        if q:basis.append((v,q))
    return sum(sum(a*b for a,b in zip(v,target))**2/q for v,q in basis)

def local_gram(sets,row):
    n=25+5*row
    plain=[[F(z>>i & 1) for i in range(n)] for z in sets]
    centered=[[a-sum(v)/n for a in v] for v in plain]
    incident=[F((M[0]>>i & 1 if row else M[i]&1)) for i in range(n)]
    gamma=projection_sq(centered,incident)
    sigma=projection_sq(plain,[1]*n)
    assert sigma<n and gamma==sigma/(25*(1-sigma/n))
    return gamma,sigma

usage=[Counter(),Counter()]
cells=[Counter(),Counter()]
weight=[F(),F()]
sigma=[F(),F()]
slot_use=[Counter(),Counter()]
degrees=[Counter(),Counter()]
local_area=[0,0]
local_second=[0,0]
total=[0,0]
for line in proof.strip().splitlines():
    mult,side,*pairs=line.split()
    mult=int(mult)
    row=int(side)
    rs=[tuple(map(int,a.split(':'))) for a in pairs]
    assert row in (0,1) and mult>0 and len(rs)>=3 and len(rs)==len(set(rs))
    labels=[]
    for r,c in rs:
        assert (r,c)[1-row]&1
        assert sum(1<<i for i in range(25) if not M[i]&c)==r
        assert sum(1<<j for j in range(30) if all(not M[i]>>j&1 for i in bits(r)))==c
        label=sizes.index((wt(r),wt(c)))
        usage[row][label]+=mult
        labels.append(label)
    assert all(labels.count(i)<=counts[i] for i in range(4))
    # Cyclic assignment of the copies of each shape on this side only.
    for _ in range(mult):
        assigned=[]
        for i in labels:
            ticket=(i,sum(slot_use[row][(i,j)] for j in range(counts[i]))%counts[i])
            assigned.append(ticket)
            slot_use[row][ticket]+=1
        assert len(set(assigned))==len(assigned)
    degrees[row][len(labels)]+=mult
    total[row]+=mult
    for j in range(25+5*row):
        sig=tuple(sorted(label for rect,label in zip(rs,labels) if rect[row]>>j&1))
        assert (not sig)==bool(M[0]>>j & 1 if row else M[j]&1)
        if sig:cells[row][sig]+=mult
    blocks=[r[row] for r in rs]
    g,s=local_gram(blocks,row)
    weight[row]+=mult*g
    sigma[row]+=mult*s
    local_area[row]+=mult*sum(map(wt,blocks))
    local_second[row]+=mult*sum(wt(x&y) for x in blocks for y in blocks)
assert sum(counts)==14 and total==[30,25]
assert cells[0]==cells[1]
for row in [0,1]:
    assert all(usage[row][k]==counts[k]*sizes[k][1-row] for k in range(4))
    for i,number in enumerate(counts):
        for j in range(number):
            assert slot_use[row][(i,j)]==sizes[i][1-row]
    assert weight[row]<65 and sigma[row]<F(9750,19)
    print('degrees',degrees[row],'sigma',sigma[row],float(sigma[row]))
    print('side',row,'Gram',weight[row],float(weight[row]))
S=sum(q*len(sig) for sig,q in cells[0].items())
Q=sum(q*len(sig)**2 for sig,q in cells[0].items())
assert sum(cells[0].values())==600 and S==726
assert 9750*Q>=19*S*S
print('Area',S,'second moment',Q,'signature counts',cells[0])

assert local_area==[S,S] and local_second==[Q,Q]
assert sum(c*x*y for c,(x,y) in zip(counts,sizes))==S
vectors=[[sig.count(i) for sig,q in cells[0].items() for _ in range(q)] for i in range(4)]
a=[sum(v) for v in vectors]
gram=[[sum(x*y for x,y in zip(v,w)) for v in vectors] for w in vectors]
assert a==[486,40,150,50]
print('gram',gram)
common=projection_sq(vectors,[1]*600)
assert F(S*S,Q)<=common<=min(sigma)<=max(sigma)<F(9750,19)
print('common shape weights',common,float(common))
assert degrees == [Counter({3:3,4:24,5:3}), Counter({3:12,4:12,5:1})]
assert Q==1066 and common==F(83301810,168097)
assert gram==[[634,12,45,30],[12,40,0,0],[45,0,168,0],[30,0,0,50]]
hist=Counter()
for sig,count in cells[0].items():
    hist[len(sig)]+=count
assert hist==Counter({1:516,2:44,3:38,4:2})
