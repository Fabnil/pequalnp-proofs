import Mathlib

open scoped BigOperators

theorem OG.S48534f4ee6b19b1d64831f90c1ba01d2 :
    ∀ (m k : ℕ) (v : Fin k → Fin m → ℤ) (a : Fin k → ℕ), (∃ j, 0 < a j) →
      (∀ i, (∑ j, (a j : ℤ) * v j i) = 0) →
        ¬ ∃ h : Fin m → ℤ, ∀ j, 0 < ∑ i, h i * v j i := by
  intro m k v a coefficient relation
  rintro ⟨h, separates⟩
  obtain ⟨positiveIndex, positiveCoefficient⟩ := coefficient
  have sumPositive : 0 < ∑ j, (a j : ℤ) * ∑ i, h i * v j i := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (Int.natCast_nonneg (a j)) (separates j).le
    · refine ⟨positiveIndex, Finset.mem_univ _, mul_pos ?_ (separates positiveIndex)⟩
      exact_mod_cast positiveCoefficient
  have sumZero : (∑ j, (a j : ℤ) * ∑ i, h i * v j i) = 0 := by
    calc
      (∑ j, (a j : ℤ) * ∑ i, h i * v j i)
          = ∑ j, ∑ i, h i * ((a j : ℤ) * v j i) := by
              simp_rw [Finset.mul_sum, mul_left_comm]
      _ = ∑ i, ∑ j, h i * ((a j : ℤ) * v j i) := Finset.sum_comm
      _ = ∑ i, h i * ∑ j, (a j : ℤ) * v j i := by simp_rw [Finset.mul_sum]
      _ = 0 := by simp [relation]
  exact (ne_of_gt sumPositive) sumZero
