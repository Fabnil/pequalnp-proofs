"""Index accepted six-variable monotone witnesses and find input relabelings."""
import argparse
from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
from time import monotonic

def main(board_path, output_path, index_only):
    root=Path(".pnp-local")
    board={"gaps": []} if index_only else json.loads(Path(board_path).read_bytes())
    targets={}
    pattern=re.compile(r"table (\d+) \* 2\^32 \+ (\d+)")
    for row in board["gaps"]:
        if row["offerable"] and row["kind"]=="prove" and row["title"].startswith("Table 2:"):
            m=pattern.search(row["title"])
            if m:
                hi,lo=map(int,m.groups())
                targets[(hi<<32)+lo]=row["id"]
    inputs=[sum(1<<x for x in range(64) if x>>i&1) for i in range(6)]
    layers=[sum(1<<x for x in range(64) if bin(x).count("1")==i) for i in range(7)]
    def tag(m):
        return tuple(bin(m&l).count("1") for l in layers)
    def invert(m):
        return sum((1-(m>>(63-x)&1))<<x for x in range(64))
    tags=defaultdict(dict)
    for table,unit in targets.items():
        tags[tag(table)][table]=unit
    out="pequalnp-proofs/lean/PEqualNP/Outside"
    files=subprocess.run(["rg","-l","--glob","L_meta_*.lean",
        r"∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6",out],
        text=True,capture_output=True).stdout.splitlines()
    defs=re.compile(r'\bdef\s+(?:witness|wit|W|mono|witnessCircuit|monoCircuit|circ)\s*:\s*(?:[\w.]+\.)?Circuit\s*:=\s*⟨\[(.*?)\],\s*(\d+)\s*⟩',re.S)
    gate=re.compile(r'⟨(?:\.|(?:[\w.]+\.))?(and|or),\s*\[\s*(\d+)\s*,\s*(\d+)\s*\]⟩')
    transforms=[(order,[sum((x>>order[j]&1)<<j for j in range(6)) for x in range(64)])
                for order in permutations(range(6))] if tags else []
    start=monotonic()
    witnesses=[]
    solutions={}
    for fp in files:
        source=Path(fp).read_text()
        for gates,out in defs.findall(source):
            records=[(op,int(a),int(b)) for op,a,b in gate.findall(gates)]
            if not records or gate.sub("",gates).replace(",","").strip():
                continue
            output=int(out)
            n=len(records)
            if output>=6+n or any(a>=6+k or b>=6+k for k,(_,a,b) in enumerate(records)):
                continue
            masks=inputs[:]
            for op,a,b in records:
                masks.append(masks[a]&masks[b] if op=="and" else masks[a]|masks[b])
            original=masks[output]
            witness={"donor":Path(fp).stem,"circuit":records,"output":output,"table":original}
            witnesses.append(witness)
            if index_only:
                continue
            for dual,mask in enumerate((original,invert(original))):
                subset=tags.get(tag(mask))
                if not subset:
                    continue
                for order,offsets in transforms:
                    table=sum((mask>>j&1)<<x for x,j in enumerate(offsets))
                    unit=subset.get(table)
                    if unit is not None:
                        cand=dict(witness,id=unit,table=table,order=order,dual=bool(dual))
                        if unit not in solutions or len(solutions[unit]["circuit"])>n:
                            solutions[unit]=cand
    (root/"runs/accepted-six-input-witnesses.json").write_text(json.dumps(witnesses)+"\n")
    Path(output_path).write_text(json.dumps(list(solutions.values()),indent=2)+"\n")
    print("Witnesses",len(witnesses),"orbit matches",len(solutions),"seconds",round(monotonic()-start,2))
    print("Shortest",[(r["id"],len(r["circuit"]),r["donor"],r["dual"])
                    for r in sorted(solutions.values(),key=lambda r:len(r["circuit"]))[:16]])

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('board', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--index-only', action='store_true')
    args = parser.parse_args()
    main(args.board, args.output, args.index_only)
