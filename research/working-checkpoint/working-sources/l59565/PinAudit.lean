import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10788
import PEqualNP.Outside.L_meta_30016
import PEqualNP.Outside.L_meta_32139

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
namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_10788.CircuitHelpers

def minor30016 (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 3) || (x 1 && x 5) || (x 1 && x 6) || (x 2 && x 4) || (x 2 && x 5) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6)

def minor32139 (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 3) || (x 1 && x 5) || (x 2 && x 4) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)

private def order0 : Fin 7 → Fin 7 := ![4, 1, 2, 0, 5, 6, 3]

set_option maxRecDepth 15000 in
theorem compare0 : (fun x : Fin 7 → Bool => pinned 0 (x ∘ order0)) = minor30016 := by
  funext x
  revert x
  decide +kernel

private def order1 : Fin 7 → Fin 7 := ![5, 0, 1, 2, 3, 4, 6]

set_option maxRecDepth 15000 in
theorem compare1 : (fun x : Fin 7 → Bool => pinned 1 (x ∘ order1)) = minor32139 := by
  funext x
  revert x
  decide +kernel

private def order3 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]

set_option maxRecDepth 15000 in
theorem compare3 : (fun x : Fin 7 → Bool => pinned 3 (x ∘ order3)) = minor32139 := by
  funext x
  revert x
  decide +kernel

private def order4 : Fin 7 → Fin 7 := ![0, 2, 1, 4, 6, 5, 3]

set_option maxRecDepth 15000 in
theorem compare4 : (fun x : Fin 7 → Bool => pinned 4 (x ∘ order4)) = minor30016 := by
  funext x
  revert x
  decide +kernel

theorem pin_lower (v : Fin 8) (hv : v ∈ tight) {s : ℕ}
    (h : HasCircuitSize 7 (pinned v) s) : 13 ≤ s := by
  fin_cases v
  · have relabeled := PermInputs.relabel_size order0 (pinned 0) s h
    rw [compare0] at relabeled
    exact PEqualNP.Outside.L_meta_30016.Base.baseLower s relabeled
  · have relabeled := PermInputs.relabel_size order1 (pinned 1) s h
    rw [compare1] at relabeled
    exact PEqualNP.Outside.L_meta_32139.Base.baseLower s relabeled
  · simp [tight] at hv
  · have relabeled := PermInputs.relabel_size order3 (pinned 3) s h
    rw [compare3] at relabeled
    exact PEqualNP.Outside.L_meta_32139.Base.baseLower s relabeled
  · have relabeled := PermInputs.relabel_size order4 (pinned 4) s h
    rw [compare4] at relabeled
    exact PEqualNP.Outside.L_meta_30016.Base.baseLower s relabeled
  · simp [tight] at hv
  · simp [tight] at hv
  · simp [tight] at hv


end PEqualNP.Outside.L_meta_59565

#print axioms PEqualNP.Outside.L_meta_59565.pin_lower
