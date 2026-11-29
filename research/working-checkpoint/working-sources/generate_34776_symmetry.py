"""Generate the three affine swaps of the two groups of equivalent input wires."""
from collections import defaultdict
from pathlib import Path
import re

root = Path('.pnp-local/tmp')
code = (root/'L-meta-34776.profile.lean').read_text()
wires = [int(v, 16) for v in re.search(r'def rawP : List ℕ := \[([^]]+)\]', code)[1].split(',')]
width = 322
selection = int(re.search(r'def AA : Nat := (0x[\da-f]+)', code)[1], 16)
target = int(re.search(r'def TG : ℕ := (0x[\da-f]+)', code)[1], 16)


def generator(a, b):
    perm = list(range(2*width))
    for groups, paired in ((range(8),False), ([j for j in range(width) if selection>>j&1], True)):
        buckets=defaultdict(list)
        def value(word, i):
            return ((word>>i)&1)+int(paired)*2*((word>>(i+width))&1)
        for i in groups:
            inputs=tuple(value(word,i) for word in wires)
            buckets[inputs,value(target,i)].append(i)
        for (inputs,output),indices in buckets.items():
            moved=list(inputs)
            moved[a],moved[b]=moved[b],moved[a]
            moved=tuple(moved)
            images=buckets[moved,output]
            assert len(indices)==len(images)
            for old,new in zip(indices,images):
                perm[old]=new
                if paired:
                    perm[old+width]=new+width
    assert all(perm[perm[i]]==i for i in range(len(perm)))
    return perm


def render(a,b):
    data=',\n   '.join(', '.join(map(str, row)) for row in (generator(a,b)[i:i+22] for i in range(0,2*width,22)))
    key=f'swap{a}{b}'
    return f'''def {key}Data : List ℕ :=
  [{data}]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem {key}Inv : Function.Involutive (permEntry {key}Data) := by decide +kernel

def {key}Action : Action :=
  (Equiv.ofInvolutive _ {key}Inv, Equiv.swap {a} {b})

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem {key}Valid : Valid {key}Action := by
  unfold Valid
  decide +kernel
'''

header='''abbrev Action := Equiv.Perm (Fin 644) × Equiv.Perm (Fin 7)

def rawWire (i : Fin 7) : ℕ := rawP.getD i.val 0 &&& mz 0

def Valid (a : Action) : Prop :=
  move a.1 (mz 0) = mz 0 ∧ move a.1 (tz 0) = tz 0 ∧
  ∀ i, move a.1 (rawWire i) = rawWire (a.2 i)

def permEntry (data : List ℕ) (i : Fin 644) : Fin 644 :=
  ⟨data.getD i.val i.val % 644, Nat.mod_lt _ (by decide)⟩
'''
(root/'34776-sym-generators.inc').write_text(header+'\n'+'\n'.join(render(a,b) for a,b in [(0,2),(0,4),(1,3)]))
