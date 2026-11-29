import DistanceBase

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- Only coordinates below one contribute a deficit on the selected part of the mask.
Its submask inequality bounds that entire deficit at once. -/
theorem l1Distance_le_of_submask_bounds (p : V → ℝ) (b : V → Bool) (ε : ℝ)
    (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) ≤ ((selectedCoordinates b).card : ℝ) + 4 * ε)
    (submask : ∀ R : Finset V, R ⊆ selectedCoordinates b →
      (R.card : ℝ) - 2 * ε ≤ ∑ i ∈ R, p i) : l1Distance p (point b) ≤ 8 * ε := by
  classical
  let R : Finset V := (selectedCoordinates b).filter fun i => p i < 1
  have sub : R ⊆ selectedCoordinates b := Finset.filter_subset _ _
  have mem (i : V) : i ∈ R ↔ b i = true ∧ p i < 1 := by
    simp [R, selectedCoordinates]
  have deficit : (∑ i ∈ R, (1 - p i)) ≤ 2 * ε := by
    have lower := submask R sub
    have same : (∑ i ∈ R, (1 - p i)) = (R.card : ℝ) - ∑ i ∈ R, p i := by
      simp [Finset.sum_sub_distrib]
    linarith
  have coordinate (i : V) : |p i - point b i| =
      p i - point b i + 2 * (if i ∈ R then 1 - p i else 0) := by
    by_cases selected : b i = true
    · have one : point b i = 1 := by simp [point, selected]
      by_cases below : p i < 1
      · have inside : i ∈ R := (mem i).mpr ⟨selected, below⟩
        rw [one, abs_of_nonpos (sub_nonpos.mpr below.le), ite_eq_left inside]
        ring
      · have outside : i ∉ R := fun h => below ((mem i).mp h).2
        simp [one, outside, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt below))]
    · have outside : i ∉ R := fun h => selected ((mem i).mp h).1
      simp [point, selected, outside, abs_of_nonneg (nonneg i)]
  have mass : (∑ i, point b i) = ((selectedCoordinates b).card : ℝ) := by
    calc
      _ = ∑ i ∈ selectedCoordinates b, (1 : ℝ) := by
        rw [selectedCoordinates, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => rfl
      _ = _ := by simp
  have indicator_sum : (∑ i, if i ∈ R then 1 - p i else 0) = ∑ i ∈ R, (1 - p i) := by
    have filter : Finset.univ.filter (fun i => i ∈ R) = R := by ext i; simp
    rw [← Finset.sum_filter, filter]
  have distance : l1Distance p (point b) = (∑ i, p i) -
      ((selectedCoordinates b).card : ℝ) + 2 * (∑ i ∈ R, (1 - p i)) := by
    unfold l1Distance
    simp_rw [coordinate]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, indicator_sum]
  linarith

end PEqualNP.ResolutionCover.Polytope
