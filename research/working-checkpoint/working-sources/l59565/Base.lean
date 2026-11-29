import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) ||
  (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 1 && x 6) ||
  (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 2 && x 7) ||
  (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def tight : Finset (Fin 8) := {0,1,3,4}

def freeEdges (x : Fin 8 → Bool) : Bool :=
  (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def pinned (v : Fin 8) (x : Fin 7 → Bool) : Bool := target (Fin.insertNth v false x)

def Basis (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 15000 in
theorem target_essential : ∀ v : Fin 8, ∃ x, target (Function.update x v (! x v)) ≠ target x := by
  intro v
  refine ⟨fun i => decide (i = (![3,3,5,0,0,0,1,0] : Fin 8 → Fin 8) v), ?_⟩
  revert v
  decide +kernel

set_option maxRecDepth 15000 in
theorem zero_cofactor_nonconstant : ∀ v : Fin 8, ∃ x y : Fin 7 → Bool, pinned v x ≠ pinned v y := by
  intro v
  fin_cases v
  all_goals
    refine ⟨fun i => true, fun i => false, ?_⟩
    decide +kernel

theorem freeEdges_imply_target (x : Fin 8 → Bool) :
    freeEdges x = true → target x = true := by
  simp only [freeEdges,target,Bool.or_eq_true,Bool.and_eq_true]
  tauto

def agreeFree (x y : Fin 8 → Bool) : Prop := ∀ v ∉ tight, x v = y v

set_option maxRecDepth 14000 in
theorem free_pivotal :
    ∀ v ∈ tight, ∀ x : Fin 8 → Bool, freeEdges x = false →
      ∃ y : Fin 8 → Bool, agreeFree x y ∧ target (Function.update y v false) = false ∧
        target (Function.update y v true) = true := by
  intro v hv x hx
  fin_cases v
  · refine ⟨fun i => if i ∈ tight then (i == 3) && !(x 5 || x 7) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · refine ⟨fun i => if i ∈ tight then (i == (if x 5 then 4 else 3)) && !(x 6) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · simp [tight] at hv
  · refine ⟨fun i => if i ∈ tight then (i == (if x 6 then 0 else 1)) && !(x 5) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · refine ⟨fun i => if i ∈ tight then (i == 1) && !(x 6 || x 7) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · simp [tight] at hv
  · simp [tight] at hv
  · simp [tight] at hv

end PEqualNP.Outside.L_meta_59565
