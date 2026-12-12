import Mathlib

open scoped BigOperators

namespace WeightedMomentSpread

/-- Coordinate-dependent sections give a signed adjustment whose
pointwise size is controlled by a weighted sum of the coordinates. -/
theorem spread {J X : Type*} [Fintype J] [DecidableEq J]
    (A : (X → ℝ) →ₗ[ℝ] (J → ℝ)) (lift : J → X → ℝ) (width : J → ℝ)
    (hA : ∀ j k, A (lift j) k = if k = j then 1 else 0)
    (hwidth : ∀ j x, |lift j x| ≤ width j) (w : J → ℝ) :
    ∃ h, A h = w ∧ ∀ x, |h x| ≤ ∑ j, |w j| * width j := by
  classical
  let h : X → ℝ := ∑ j, w j • lift j
  refine ⟨h, ?_, ?_⟩
  · funext k
    simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hA]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro x
    have hx : h x = ∑ j, w j * lift j x := by
      simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx]
    calc
      _ ≤ ∑ j, |w j * lift j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hwidth j x) (abs_nonneg _)

end WeightedMomentSpread
