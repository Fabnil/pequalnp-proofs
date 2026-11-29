import SparseBase

namespace PEqualNP.MonotoneMatching

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def project {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) (X : Fin n → Bool) : Fin m → Bool :=
  fun i => (σ i).elim id X

private def rewire {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) (i : Nat) : Nat :=
  if raw : i < m then (σ ⟨i,raw⟩).elim (fun b => if b then n+1 else n) Fin.val
  else n + (i-m)

private def projectGate {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (rewire σ)⟩

private def projectCircuit {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) (C : Circuit) : Circuit :=
  ⟨C.gates.map (projectGate σ), rewire σ C.output⟩

private theorem rewire_lt {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) {i j : Nat}
    (bound : i < m+2+j) : rewire σ i < n+2+j := by
  unfold rewire
  split
  next raw =>
    cases σ ⟨i,raw⟩ with
    | inl b => cases b <;> simp <;> omega
    | inr p =>
      have small := p.isLt
      simp
      omega
  next => omega

private theorem projected_read {m n : Nat} (σ : Fin m → Bool ⊕ Fin n)
    (X : Fin n → Bool) (tail : List Bool) (i : Nat) :
    (List.ofFn X ++ (false :: true :: tail)).getD (rewire σ i) false =
      (List.ofFn (project σ X) ++ (false :: true :: tail)).getD i false := by
  by_cases raw : i < m
  · have sourceBound : i < (List.ofFn (project σ X)).length := by simpa using raw
    rw [List.getD_append _ _ _ _ sourceBound, List.getD_eq_getElem _ _ sourceBound,
      List.getElem_ofFn, rewire, dite_eq_left raw]
    change (List.ofFn X ++ (false :: true :: tail)).getD
      ((σ ⟨i,raw⟩).elim (fun b => if b then n+1 else n) Fin.val) false =
      (σ ⟨i,raw⟩).elim id X
    cases σ ⟨i,raw⟩ with
    | inl b =>
      cases b
      · change (List.ofFn X ++ (false :: true :: tail)).getD n false = false
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp
      · change (List.ofFn X ++ (false :: true :: tail)).getD (n+1) false = true
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp
    | inr p =>
      have targetBound : p.val < (List.ofFn X).length := by simp
      change (List.ofFn X ++ (false :: true :: tail)).getD p.val false = X p
      rw [List.getD_append _ _ _ _ targetBound, List.getD_eq_getElem _ _ targetBound,
        List.getElem_ofFn]
  · rw [rewire, dite_eq_right raw]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _
      (by simpa using Nat.le_of_not_gt raw)]
    simp

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem projected_fold {m n : Nat} (σ : Fin m → Bool ⊕ Fin n)
    (X : Fin n → Bool) (gs : List Gate) (tail : List Bool) :
    ∃ result : List Bool,
      gs.foldl appendGate (List.ofFn (project σ X) ++ (false :: true :: tail)) =
        List.ofFn (project σ X) ++ (false :: true :: result) ∧
      (gs.map (projectGate σ)).foldl appendGate (List.ofFn X ++ (false :: true :: tail)) =
        List.ofFn X ++ (false :: true :: result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let value := g.op.eval
      (g.inputs.map fun i => (List.ofFn (project σ X) ++ (false :: true :: tail)).getD i false)
    have same : (projectGate σ g).op.eval
        ((projectGate σ g).inputs.map fun i => (List.ofFn X ++ (false :: true :: tail)).getD i false) =
        value := by
      simp only [projectGate, List.map_map, value]
      congr 2
      exact funext (projected_read σ X tail)
    obtain ⟨result,old,new⟩ := ih (tail ++ [value])
    exact ⟨result,
      by simpa only [List.foldl_cons, appendGate, List.append_assoc, List.cons_append, value]
        using old,
      by simpa only [List.map_cons, List.foldl_cons, appendGate, same, List.append_assoc,
        List.cons_append] using new⟩

private theorem projected_wire {m n : Nat} (σ : Fin m → Bool ⊕ Fin n) (C : Circuit)
    (X : Fin n → Bool) (i : Nat) :
    ((projectCircuit σ C).wires (input X)).getD (rewire σ i) false =
      (C.wires (input (project σ X))).getD i false := by
  obtain ⟨result,old,new⟩ := projected_fold σ X C.gates []
  change C.wires (input (project σ X)) =
    List.ofFn (project σ X) ++ (false :: true :: result) at old
  change (projectCircuit σ C).wires (input X) =
    List.ofFn X ++ (false :: true :: result) at new
  rw [old, new]
  exact projected_read σ X result i

private theorem projected_back {m n : Nat} (σ : Fin m → Bool ⊕ Fin n)
    {C : Circuit} (back : ReadsBack (m+2) C) : ReadsBack (n+2) (projectCircuit σ C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [projectCircuit] using hj
  have mapped : gateAt (projectCircuit σ C) j = projectGate σ (gateAt C j) := by
    have mappedBound : j < (C.gates.map (projectGate σ)).length := by simpa using old
    simp only [gateAt, projectCircuit, List.getD_eq_getElem _ _ mappedBound,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [mapped] at hi
  obtain ⟨previous,used,rfl⟩ := List.mem_map.mp hi
  exact rewire_lt σ (back j old previous used)

theorem monotone_projection {m n k : Nat} (σ : Fin m → Bool ⊕ Fin n) {C : Circuit}
    (fit : Admissible m k C) (mono : Monotone2 C) :
    ∃ D, Admissible n k D ∧ Monotone2 D ∧
      ∀ X, D.eval (input X) = C.eval (input (project σ X)) := by
  have fan : FanInTwo (projectCircuit σ C) := by
    intro g hg
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp hg
    exact ⟨(fit.1 old member).1, by simpa [projectGate] using (fit.1 old member).2⟩
  have size : (projectCircuit σ C).size = C.size := by simp [Circuit.size, projectCircuit]
  have output : (projectCircuit σ C).output < n+2+(projectCircuit σ C).size := by
    rw [size]
    exact rewire_lt σ fit.2.2.1
  have mono' : Monotone2 (projectCircuit σ C) := by
    intro g hg
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp hg
    exact ⟨(mono old member).1, by simpa [projectGate] using (mono old member).2⟩
  exact ⟨projectCircuit σ C,⟨fan,projected_back σ fit.2.1,output,size.trans_le fit.2.2.2⟩,
    mono',fun X => projected_wire σ C X C.output⟩

end PEqualNP.MonotoneMatching
