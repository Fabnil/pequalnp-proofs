"""Check one representative per orbit in the circuit certificate."""
from collections import deque
from pathlib import Path
import re
import subprocess

root=Path('.pnp-local/tmp')
base=subprocess.check_output(['git','-C','pequalnp-proofs','show',
    '676546737:lean/PEqualNP/Outside/L_meta_34776.lean'],text=True)
sym=(root/'L-meta-34776.symmetry-fast.lean').read_text()
sym=sym[sym.index('namespace Symmetry'):].rstrip()


def swap(z, a, b):
    if ((z>>a) ^ (z>>b)) & 1:
        return z ^ (1<<a) ^ (1<<b)
    return z


def generate_level(level):
    line=re.search(r'def tab'+str(level)+r' : List \(ℕ × ℕ\) := (.*)',base)[1]
    entries=[tuple(map(int,p)) for p in re.findall(r'\((\d+), (\d+)\)',line)]
    remaining=set(entries)
    text=[]
    closures={3:'exact project3 (show ({z}, {l}) ∈ tab3 by decide) e he',
              2:'exact project2 (show ({z}, {l}) ∈ tab2 by decide) e he',
              1:'exact project1 (show ({z}, {l}) ∈ tab1 by decide) e he'}
    for z,l in sorted(entries):
        if (z,l) not in remaining:
            continue
        remaining.remove((z,l))
        text.append(f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i{level}_{z} : Imp {z} {l} := by
  refine imp_okE (e := ({z}, {l})) (by decide +kernel) (fun e he => ?_)
  {closures[level].format(z=z,l=l)}
''')
        pending=deque([z])
        while pending:
            value=pending.popleft()
            for a,b in [(0,2),(0,4),(1,3)]:
                child=swap(value,a,b)
                if (child,l) not in remaining:
                    continue
                remaining.remove((child,l))
                text.append(f'''set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i{level}_{child} : Imp {child} {l} :=
  Symmetry.imp_move Symmetry.swap{a}{b}Valid (by decide +kernel) i{level}_{value}
''')
                pending.append(child)
    assert not remaining
    clauses=' | '.join('rfl' for _ in entries)
    goals='\n'.join(f'  · exact i{level}_{z}' for z,_ in entries)
    text.append(f'''lemma i{level} : ∀ e ∈ tab{level}, Imp e.1 e.2 := by
  intro e he
  simp only [tab{level}, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {clauses}
{goals}
''')
    return '\n'.join(text)

bridges={
3:'''lemma project3 {x : ℕ × ℕ} (hx : x ∈ tab3) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 pr3 x hx
  simp only [List.isEmpty_iff] at h
  simp [h] at he
''',
2:'''lemma project2 {x : ℕ × ℕ} (hx : x ∈ tab2) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 (List.all_eq_true.1 pr2 x hx) e he
  rw [List.contains_iff_mem] at h
  exact i3 e h
''',
1:'''lemma project1 {x : ℕ × ℕ} (hx : x ∈ tab1) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 (List.all_eq_true.1 pr1 x hx) e he
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  exact h.elim (i2 e) (i3 e)
'''}
start='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nlemma c3'
end='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nlemma ok0_0'
assert base.count(start)==base.count(end)==1
new_projections='\n'.join(bridges[level]+'\n'+generate_level(level) for level in (3,2,1))
base=base[:base.index(start)]+sym+'\n\n'+new_projections+'\n'+base[base.index(end):]
base,n=re.subn(r'(lemma ok0_\d+ : chk 0 12 \d+) FF FF',r'\1 Symmetry.pairMask Symmetry.notMask',base)
assert n==13
begin='  refine imp_full p0_ok (by decide) (fun x hx => ?_) (Or.inr fun t ht => ?_)'
new='''  refine imp_of p0_ok (by decide) (fun x hx => ?_)
    (Or.inr fun t ht => ⟨[(Symmetry.pairMask, Symmetry.notMask)], by simp, ?_,
      fun k S hS hm hc => Symmetry.first_representative k t S hS hm hc⟩)'''
assert base.count(begin)==1
base=base.replace(begin,new)
follow='  interval_cases t\n  · exact ok0_0'
assert base.count(follow)==1
base=base.replace(follow,'  intro p hp\n  simp only [List.mem_singleton] at hp\n  subst p\n  interval_cases t\n  · exact ok0_0')
assert 'import PEqualNP.Outside' not in base
assert 'sorry' not in base and 'native_decide' not in base
assert len(base.encode()) < 512*1024
(root/'L-meta-34776.symmetry-ready.lean').write_text(base)
print('Candidate Lean bytes',len(base.encode()))
