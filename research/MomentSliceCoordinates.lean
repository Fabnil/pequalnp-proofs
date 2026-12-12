import Mathlib

namespace MomentSliceCoordinates

/-- The evaluation of a transformed moment row on a slice. -/
theorem summed_supersets_on_slice {I : Type*} [DecidableEq I]
    (A x : Finset I) (j : ℕ) (hsize : A.card ≤ j) :
    (∑ S ∈ x.powersetCard j, if A ⊆ S then (1 : ℕ) else 0) =
      if A ⊆ x then (x.card - A.card).choose (j - A.card) else 0 := by
  rw [← Finset.sum_filter]
  by_cases hsub : A ⊆ x
  · simp [hsub, Finset.card_filter_powersetCard_subset A x j hsub hsize]
  · have empty : (x.powersetCard j).filter (A ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hs
      have hp := Finset.mem_filter.mp hs
      exact hsub (hp.2.trans (Finset.mem_powersetCard.mp hp.1).1)
    simp [hsub, empty]

/-- With total initial rank at most m, m+1 intervals force a stationary interval. -/
theorem exists_equal_step (r : ℕ → ℕ) (m : ℕ)
    (anti : Antitone r) (initial : r 0 ≤ m) :
    ∃ i < m + 1, r i = r (i + 1) := by
  by_contra! unequal
  have charge : ∀ i ≤ m + 1, r i + i ≤ r 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have prior := ih (by omega)
      have down : r (i + 1) ≤ r i := anti (Nat.le_succ i)
      have ne := unequal i (by omega)
      have next : r (i + 1) + (i + 1) ≤ r 0 := by omega
      exact next
  have bad := charge (m + 1) le_rfl
  omega

/-- On nested slice sets, a stationary total rank forces all blocks stationary. -/
theorem equal_components_of_equal_sum {I : Type*} [Fintype I]
    (r q : I → ℕ) (down : ∀ i, q i ≤ r i)
    (eq : (∑ i, q i) = ∑ i, r i) : ∀ i, q i = r i := by
  intro i
  by_contra ne
  have strict : q i < r i := lt_of_le_of_ne (down i) ne
  have sums : (∑ j, q j) < ∑ j, r j :=
    Finset.sum_lt_sum (fun j _ => down j) ⟨i, Finset.mem_univ i, strict⟩
  omega

end MomentSliceCoordinates
