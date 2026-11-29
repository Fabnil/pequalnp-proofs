from itertools import combinations_with_replacement
from time import monotonic

pairs=list(combinations_with_replacement(range(6),2))
universe=(1<<len(pairs))-1
inputs=[sum(1<<k for k,(i,j) in enumerate(pairs) if v==i or v==j) for v in range(6)]
target=sum(1<<k for k,(i,j) in enumerate(pairs) if 100913>>(6*i+j)&1)
prefixes=[
    [('or',1,2),('or',3,6),('not',7,7),('and',0,8)],
    [('or',1,2),('or',3,6),('not',7,7)],
    [('or',3,5),('or',3,4)],
    [('or',1,2),('or',4,5)],
]
end=monotonic()+18

def operation(op,left,right):
    if op=='not':
        return universe ^ left
    return left & right if op=='and' else left | right

for prefix in prefixes:
    budget=9-len(prefix)
    wire_values=inputs.copy()
    for op,a,b in prefix:
        wire_values.append(operation(op,wire_values[a],wire_values[b]))
    by_mask={x:('leaf',w,w) for w,x in reversed(list(enumerate(wire_values)))}
    layers=[list(by_mask)]

    def emit(roots,root_op):
        gates=prefix.copy()
        wires={}
        def run(mask):
            if mask in wires:
                return wires[mask]
            op,a,b=by_mask[mask]
            if op=='leaf':
                return a
            l=run(a)
            r=run(b) if op != 'not' else l
            w=6+len(gates)
            gates.append((op,l,r))
            wires[mask]=w
            return w
        ws=[run(x) for x in roots]
        if root_op is not None:
            out=6+len(gates)
            gates.append((root_op,ws[0],ws[-1]))
        else:
            out=ws[0]
        if len(gates)<=9:
            v=inputs.copy()
            for op,a,b in gates:
                v.append(operation(op,v[a],v[b]))
            assert v[out]==target
            print('witness',out,gates,flush=True)
            raise SystemExit(0)

    for cost in range(1,min(budget+2,8)):
        if monotonic()>end:
            raise SystemExit('bounded time limit')
        layer=[]
        layers.append(layer)
        def put(value,op,a,b):
            if value not in by_mask:
                by_mask[value]=op,a,b
                layer.append(value)
        for a in layers[cost-1]:
            put(universe^a,'not',a,a)
        for left_cost in range((cost+1)//2):
            rc=cost-1-left_cost
            ls,rs=layers[left_cost],layers[rc]
            for i,a in enumerate(ls):
                if i%256==0 and monotonic()>end:
                    raise SystemExit('bounded time limit')
                for j in range(i+1 if left_cost==rc else 0,len(rs)):
                    b=rs[j]
                    put(a&b,'and',a,b)
                    put(a|b,'or',a,b)
        if target in by_mask:
            emit([target],None)
    for op,active,polarity in (('or',target,0),('and',universe^target,universe)):
        eligible=[x^polarity for x in by_mask if (x^polarity)&active==x^polarity]
        eligible.sort(key=lambda a:-a.bit_count() if hasattr(a,'bit_count') else -bin(a).count('1'))
        for i,a in enumerate(eligible):
            if i%100==0 and monotonic()>end:
                raise SystemExit('bounded time limit')
            todo=active^a
            for b in eligible[i+1:]:
                if b&todo==todo:
                    emit([a^polarity,b^polarity],op)
    print('searched',prefix,len(by_mask),flush=True)
