import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ParityPatternProtocol

private theorem point_indicator {κ : Type*} [Fintype κ] (x u : κ → ZMod 2) :
    (∏ j, (1 + u j + x j)) = if ∀ j, x j = u j then 1 else 0 := by
  classical
  have hbit : ∀ a b : ZMod 2, 1 + b + a = if a = b then 1 else 0 := by decide
  simp_rw [hbit]
  by_cases h : ∀ j, x j = u j
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private def rowTerm {κ : Type*} [Fintype κ] [LinearOrder κ]
    (u x : κ → ZMod 2) (j : κ) : ZMod 2 :=
  u j * (∏ i ∈ Finset.univ.filter (· < j), (1 + x i)) *
    ∏ i ∈ Finset.univ.filter (j < ·), (1 + u i + x i)

private theorem sum_rowTerm {κ : Type*} [Fintype κ] [LinearOrder κ]
    (u x : κ → ZMod 2) :
    (∑ j, rowTerm u x j) =
      (if ∀ j, x j = 0 then 1 else 0) + (if ∀ j, x j = u j then 1 else 0) := by
  classical
  have hbit : ∀ a b : ZMod 2, 1 + b + a + b = 1 + a := by decide
  have hsplit := Finset.prod_add_ordered
    (Finset.univ : Finset κ) (fun j => 1 + u j + x j) u
  simp only [hbit] at hsplit
  change (∏ j, (1 + x j)) = (∏ j, (1 + u j + x j)) + ∑ j, rowTerm u x j at hsplit
  have hparity : ∀ a b c : ZMod 2, a = b + c → c = a + b := by decide
  have heq := hparity _ _ _ hsplit
  have hzero := point_indicator x (fun _ => 0)
  simp only [add_zero] at hzero
  rw [hzero, point_indicator] at heq
  exact heq

/-- The parity of the number of zero rows plus the number of rows equal to
their prescribed patterns is a sum of functions each missing one whole column. -/
theorem two_pattern_parity_has_local_views {ι κ : Type*}
    [Fintype ι] [Fintype κ] [LinearOrder κ] (u : ι → κ → ZMod 2) :
    ∃ score : κ → (ι → κ → ZMod 2) → ZMod 2,
      (∀ j (X Y : ι → κ → ZMod 2),
        (∀ i l, l ≠ j → X i l = Y i l) → score j X = score j Y) ∧
      (∀ X : ι → κ → ZMod 2, (∑ j, score j X) = ∑ i,
        ((if ∀ j, X i j = 0 then 1 else 0) + (if ∀ j, X i j = u i j then 1 else 0))) := by
  classical
  refine ⟨fun j X => ∑ i, rowTerm (u i) (X i) j, ?_, ?_⟩
  · intro j X Y hview
    apply Finset.sum_congr rfl
    intro i _
    unfold rowTerm
    congr 1
    · congr 1
      apply Finset.prod_congr rfl
      intro l hl
      rw [hview i l (ne_of_lt (Finset.mem_filter.mp hl).2)]
    · apply Finset.prod_congr rfl
      intro l hl
      rw [hview i l (ne_of_gt (Finset.mem_filter.mp hl).2)]
  · intro X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => sum_rowTerm (u i) (X i))

end PEqualNP.Research.ParityPatternProtocol

#print axioms PEqualNP.Research.ParityPatternProtocol.two_pattern_parity_has_local_views
