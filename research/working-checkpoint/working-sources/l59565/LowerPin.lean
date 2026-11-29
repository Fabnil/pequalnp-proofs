namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers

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
