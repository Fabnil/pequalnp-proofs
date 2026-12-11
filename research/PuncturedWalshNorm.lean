import Mathlib

open scoped BigOperators

namespace PuncturedWalsh

/-- A nonnegative matrix with column Gram row sums bounded by r
has square norm at most r. -/
theorem sum_sq_mul_le_of_column_gram {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (r : ℝ) (x : ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hGram : ∀ j, (∑ k, ∑ i, A i j * A i k) ≤ r) :
    (∑ i, (∑ j, A i j * x j) ^ 2) ≤ r * ∑ j, x j ^ 2 := by
  let B : ι → ι → ℝ := fun j k => ∑ i, A i j * A i k
  have hB (j k : ι) : 0 ≤ B j k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i j) (hA i k)
  have hSym (j k : ι) : B j k = B k j := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hSwap :
      (∑ j, ∑ k, B j k * x k ^ 2) = ∑ j, ∑ k, B j k * x j ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hSym k j]
  calc
    (∑ i, (∑ j, A i j * x j) ^ 2) = ∑ j, ∑ k, B j k * (x j * x k) := by
      simp_rw [B, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, ∑ k, B j k * (x j ^ 2 + x k ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (hB j k)
      linarith [sq_nonneg (x j - x k)]
    _ = ∑ j, (∑ k, B j k) * x j ^ 2 := by
      simp only [← Finset.sum_div, mul_add, Finset.sum_add_distrib]
      rw [hSwap]
      simp only [Finset.sum_mul]
      ring
    _ ≤ r * ∑ j, x j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hGram j) (sq_nonneg _)

/-- Zero diagonal, entries in [0,1], and column-pair codegree at most two
give a bound on every quadratic evaluation of the adjacency matrix. -/
theorem adjacency_form_le_of_codegree {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hA' : ∀ i j, A i j ≤ 1)
    (hDiag : ∀ j, A j j = 0)
    (hCodegree : ∀ j k, j ≠ k → (∑ i, A i j * A i k) ≤ 2) :
    (∑ j, x j * (∑ k, A j k * x k)) ≤ Real.sqrt (3 * ((n : ℝ) - 1)) * ∑ j, x j ^ 2 := by
  have hCol (j : Fin n) : (∑ i, A i j * A i j) ≤ (n : ℝ) - 1 := by
    calc
      _ ≤ ∑ i : Fin n, (1 - (if i = j then 1 else 0) : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst i
          simp [hDiag]
        · simp only [hij, ite_false, sub_zero]
          calc
            A i j * A i j ≤ 1 * A i j :=
              mul_le_mul_of_nonneg_right (hA' i j) (hA i j)
            _ ≤ 1 := by simpa using hA' i j
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hRows (j : Fin n) : (∑ k, ∑ i, A i j * A i k) ≤ 3 * ((n : ℝ) - 1) := by
    calc
      _ ≤ ∑ k : Fin n, (2 + (if k = j then (n : ℝ) - 3 else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hjk : k = j
        · subst k
          simp only [ite_true]
          linarith [hCol j]
        · simpa [hjk] using hCodegree j k (Ne.symm hjk)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0 : ℝ) ≤ 3 * ((n : ℝ) - 1) := by linarith
  have hsq := sum_sq_mul_le_of_column_gram A _ x hA hRows
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (∑ j, x j * (∑ k, A j k * x k)) ^ 2 ≤
        (∑ j, x j ^ 2) * (∑ j, (∑ k, A j k * x k) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x _
    _ ≤ (∑ j, x j ^ 2) * (3 * ((n : ℝ) - 1) * ∑ j, x j ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = (Real.sqrt (3 * ((n : ℝ) - 1)) * ∑ j, x j ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr]
      ring

end PuncturedWalsh

#print axioms PuncturedWalsh.adjacency_form_le_of_codegree
