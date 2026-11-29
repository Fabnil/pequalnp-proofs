"""Find exact six-input witnesses by adding a gate to a tight five-input cofactor."""
from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT=Path(".pnp-local")
F=(1<<32)-1
VARS=[sum(1<<x for x in range(32) if x>>i&1) for i in range(5)]
ORDERS=[(p,[sum((x>>j&1)<<p[j] for j in range(5)) for x in range(32)])
        for p in permutations(range(5))]

def transform(table,indices):
    return sum((table>>y&1)<<x for x,y in enumerate(indices))

def restrict_table(table,position,value):
    low=(1<<position)-1
    return sum((table>>((x&low)|(value<<position)|(x>>position<<(position+1)))&1)<<x for x in range(32))

def evaluate(gates,out,masks):
    wires=masks.copy()
    for op,a,b in gates:
        wires.append(wires[a]&wires[b] if op=="and" else wires[a]|wires[b])
    return wires[out]

def reduce_witness(witness,removed,constant):
    words=VARS[:removed]+[F if constant else 0]+VARS[removed:]
    gate_list=[]
    by_value={v:i for i,v in enumerate(VARS)}
    for op,a,b in witness["circuit"]:
        x,y=words[a],words[b]
        value=x&y if op=="and" else x|y
        if value not in by_value and value not in (0,F):
            assert x in by_value and y in by_value
            by_value[value]=5+len(gate_list)
            gate_list.append((op,by_value[x],by_value[y]))
        words.append(value)
    table=words[witness["output"]]
    if table not in by_value:
        return None
    output=by_value[table]
    live={}
    def mark(w):
        if w<5 or w in live:
            return
        gate=gate_list[w-5]
        live[w]=gate
        mark(gate[1])
        mark(gate[2])
    mark(output)
    order={i:i for i in range(5)}
    order.update({w:5+i for i,w in enumerate(sorted(live))})
    reduced=tuple((live[w][0],order[live[w][1]],order[live[w][2]]) for w in sorted(live))
    output=order[output]
    assert evaluate(reduced,output,VARS)==table
    return table,reduced,output

def insertion(gates,out,wire,chosen,mode):
    expanded=[]
    substitute=0 if wire<5 else wire-4
    for i, (op,a,b) in enumerate(gates):
        if i==substitute:
            expanded.append(("and" if mode==1 else "or",wire if wire<5 else wire+1,5))
        def idx(ref,side):
            if (i,side) in chosen:
                return 6+substitute
            return ref if ref<5 else ref+1+int(ref-5>=substitute)
        expanded.append((op,idx(a,0),idx(b,1)))
    if substitute==len(gates):
        expanded.append(("and" if mode==1 else "or",wire if wire<5 else wire+1,5))
    final=6+substitute if (len(gates),0) in chosen else (out if out<5 else out+1+int(out-5>=substitute))
    return expanded,final

def main(board_file,output_file):
    start=monotonic()
    root="pequalnp-proofs/lean/PEqualNP/Outside"
    lines=subprocess.run(["rg","-n","--no-heading","--glob","L_meta_*.lean",
                          r"HasCircuitSize 5 .*Nat\.testBit",root],
                        text=True,capture_output=True,check=False).stdout.splitlines()
    lower={}
    pat=re.compile(r'HasCircuitSize 5 \(fun \w+ : Fin 5 → Bool => Nat\.testBit (0x[\da-fA-F]+|\d+) .*?\) \w+\)?:?(?: →)? \s*(\d+) ≤ \w+')
    for line in lines:
        m=pat.search(line)
        if not m:
            continue
        path,lineno,_=line.split(":",2)
        value=int(m[1],0)
        bound=int(m[2])
        for order,indices in ORDERS:
            table=transform(value,indices)
            old=lower.get(table,(0,))
            if bound>old[0]:
                lower[table]=(bound,Path(path).stem,int(lineno),value,order)
    board=json.loads(Path(board_file).read_bytes())
    targets=defaultdict(list)
    regex=re.compile(r"table (\d+) \* 2\^32 \+ (\d+)")
    for row in board["gaps"]:
        if not row["offerable"] or row["kind"]!="prove" or not row["title"].startswith("Table 2:"):
            continue
        p=regex.search(row["title"])
        if p is None:
            continue
        hi,lo=map(int,p.groups())
        table=(hi<<32)+lo
        for pin in range(6):
            pair=[restrict_table(table,pin,b) for b in (0,1)]
            if pair[0]==pair[1]:
                continue
            for value in (0,1):
                base,other=pair[value],pair[1-value]
                donor=lower.get(base)
                if donor is None:
                    continue
                for order,indices in ORDERS:
                    mapped_base,mapped_other=transform(base,indices),transform(other,indices)
                    targets[(mapped_base,value,donor[0])].append(
                        (mapped_other,row["id"],table,pin,order,donor))
    print("Cofactor tests",sum(map(len,targets.values())),flush=True)
    witnesses=json.loads((ROOT/"runs/accepted-six-input-witnesses.json").read_bytes())
    found={}
    seen=set()
    for w in witnesses:
        for i in range(6):
            for val in (0,1):
                result=reduce_witness(w,i,val)
                if not result or result in seen:
                    continue
                seen.add(result)
                mask,gates,out=result
                size=len(gates)
                possible=[(b,targets.get((mask,b,size))) for b in (0,1)]
                for b,checks in possible:
                    if not checks:
                        continue
                    available=defaultdict(list)
                    for row in checks:
                        if row[1] not in found:
                            available[row[0]].append(row)
                    if not available:
                        continue
                    paths=defaultdict(list)
                    for k,(_,a,c) in enumerate(gates):
                        paths[a].append((k,0))
                        paths[c].append((k,1))
                    paths[out].append((len(gates),0))
                    override=0 if b==1 else F
                    for wire,uses in paths.items():
                        for subset in range(1,1<<len(uses)):
                            chosen={uses[j] for j in range(len(uses)) if subset>>j&1}
                            values=VARS[:]
                            for k,(op,a,c) in enumerate(gates):
                                x=override if (k,0) in chosen else values[a]
                                y=override if (k,1) in chosen else values[c]
                                values.append(x&y if op=="and" else x|y)
                            mask2=override if (len(gates),0) in chosen else values[out]
                            if mask2 not in available:
                                continue
                            expanded,output=insertion(gates,out,wire,chosen,b)
                            for _,unit,table,pin,order,donor in available[mask2]:
                                if unit in found:
                                    continue
                                kept=[k for k in range(6) if k!=pin]
                                ren=[kept[j] for j in order]+[pin]
                                remap=lambda j: ren[j] if j<6 else j
                                circuit=[(op,remap(a),remap(c)) for op,a,c in expanded]
                                target_out=remap(output)
                                input_masks=[sum(1<<x for x in range(64) if x>>j&1) for j in range(6)]
                                assert evaluate(circuit,target_out,input_masks)==table,unit
                                found[unit]={"id":unit,"table":table,"circuit":circuit,"output":target_out,
                                             "pin":pin,"value":b,"lowerSource":donor,"graftSource":w["donor"]}
                                print("Exact candidate",unit,len(circuit),donor[1],w["donor"],flush=True)
    Path(output_file).write_text(json.dumps(list(found.values()),indent=2)+"\n")
    print("Total",len(found),"seconds",round(monotonic()-start,2))

if __name__=="__main__":
    main(*sys.argv[1:])
