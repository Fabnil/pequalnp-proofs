import Mathlib

namespace ParityHalfFrequencies

variable {I : Type*} [DecidableEq I]

def toggle (D A : Finset I) : Finset I := (A \ D) ∪ (D \ A)

theorem subset_union_toggle (D A : Finset I) :
    D ⊆ A ∪ toggle D A := by
  intro i hi
  by_cases ha : i ∈ A
  · exact Finset.mem_union_left _ ha
  · have hd : i ∈ D \ A := Finset.mem_sdiff.mpr ⟨hi, ha⟩
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hd)

theorem paired_card_lower (D A : Finset I) :
    D.card ≤ A.card + (toggle D A).card :=
  (Finset.card_le_card (subset_union_toggle D A)).trans (Finset.card_union_le _ _)

/-- The coefficient relation is the one induced by multiplication by a parity character. -/
theorem low_degree_pairing_zero (D : Finset I) (a : Finset I → ℝ) (phase : ℝ) (s : ℕ)
    (degree : ∀ A, a A ≠ 0 → A.card ≤ s)
    (paired : ∀ A, a A = phase * a (toggle D A))
    (strict : 2 * s < D.card) : a = 0 := by
  funext A
  by_contra h
  have ha : a A ≠ 0 := h
  have hb : a (toggle D A) ≠ 0 := by
    intro hzero
    rw [paired A, hzero, mul_zero] at ha
    exact ha rfl
  have cardinal := paired_card_lower D A
  have da := degree A ha
  have db := degree (toggle D A) hb
  omega

/-- Saturation of the parity degree bound leaves middle-weight frequencies inside D. -/
theorem middle_weight_of_pair (D A : Finset I) (s : ℕ)
    (size : D.card = 2 * s) (a : A.card ≤ s) (b : (toggle D A).card ≤ s) :
    A.card = s ∧ A ⊆ D := by
  have lower := paired_card_lower D A
  have union_eq : D = A ∪ toggle D A := by
    apply Finset.eq_of_subset_of_card_le (subset_union_toggle D A)
    have upper := Finset.card_union_le A (toggle D A)
    omega
  refine ⟨by omega, ?_⟩
  rw [union_eq]
  exact Finset.subset_union_left

/-- Fixing the first half and averaging over parity on the second half leaves two frequencies. -/
theorem calibrated_survivors (S T A : Finset I) (s : ℕ)
    (sizeS : S.card = s) (sizeT : T.card = s)
    (sizeA : A.card = s) (contained : A ⊆ S ∪ T)
    (survives : Disjoint A T ∨ T ⊆ A) : A = S ∨ A = T := by
  rcases survives with none | all
  · left
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro i ha
    rcases Finset.mem_union.mp (contained ha) with hs | ht
    · exact hs
    · exact (Finset.disjoint_left.mp none ha ht).elim
  · right
    exact (Finset.eq_of_subset_of_card_le all (by omega)).symm

end ParityHalfFrequencies
