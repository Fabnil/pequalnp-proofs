import Mathlib

namespace PEqualNP.Research.PrefixFibrePotential

/-- Multiplicity after extending the output prefix grows by the squared
deviations of its child multiplicities. This is the unnormalized identity. -/
theorem squared_deviation (n : ℕ) (c : ℤ) (counts : Fin n → ℤ)
    (balance : ∑ i, counts i = (n : ℤ) * c) :
    (∑ i, (counts i - c)^2) = (∑ i, (counts i)^2) - (n : ℤ) * c^2 := by
  calc
    (∑ i, (counts i - c)^2) = ∑ i, ((counts i)^2 - (2*c) * counts i + c^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, (counts i)^2) - (2*c) * (∑ i, counts i) + (n : ℤ) * c^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    _ = _ := by rw [balance]; ring

/-- An unequal child forces a second unequal child, so integral
counts give at least two units of squared deviation. -/
theorem unequal_gap (n : ℕ) (c : ℤ) (counts : Fin n → ℤ)
    (balance : ∑ i, counts i = (n : ℤ) * c)
    (mismatch : ∃ i, counts i ≠ c) :
    2 ≤ (∑ i, (counts i)^2) - (n : ℤ) * c^2 := by
  classical
  rw [← squared_deviation n c counts balance]
  obtain ⟨i, hi⟩ := mismatch
  have sumZero : ∑ j, (counts j - c) = 0 := by
    simp [Finset.sum_sub_distrib, balance]
  have second : ∃ j, j ≠ i ∧ counts j ≠ c := by
    by_contra! unique
    have reduce : (∑ j, (counts j - c)) = counts i - c := by
      apply Finset.sum_eq_single i
      · intro j _ neq
        rw [unique j neq, sub_self]
      · simp
    apply hi
    omega
  obtain ⟨j, hji, hj⟩ := second
  have positive {a : ℤ} (ha : a ≠ c) : 1 ≤ (a - c)^2 := by
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
    omega
  calc
    (2 : ℤ) ≤ (counts i - c)^2 + (counts j - c)^2 := by
      have p := positive hi
      have q := positive hj
      omega
    _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (counts k - c)^2 := by
      simp [Ne.symm hji]
    _ ≤ ∑ k, (counts k - c)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro k _ _
        positivity)

/-- Conditional expected multiplicity grows by at least 2/(n*K)
at each unequal split with positive parent multiplicity c ≤ K. -/
theorem normalized_unequal_gap (n K c : ℕ) (counts : Fin n → ℕ)
    (positiveN : 0 < n) (positiveC : 0 < c) (cap : c ≤ K)
    (balance : ∑ i, counts i = n * c)
    (mismatch : ∃ i, counts i ≠ c) :
    (2 : ℚ) / ((n : ℚ) * K) ≤
      (∑ i, (counts i : ℚ)^2) / ((n : ℚ) * c) - c := by
  have balanceZ : ∑ i, (counts i : ℤ) = (n : ℤ) * c := by exact_mod_cast balance
  have mismatchZ : ∃ i, (counts i : ℤ) ≠ c := by
    obtain ⟨i, hi⟩ := mismatch
    exact ⟨i, by exact_mod_cast hi⟩
  have gapZ := unequal_gap n (c : ℤ) (fun i => (counts i : ℤ)) balanceZ mismatchZ
  have gapQ : (2 : ℚ) ≤ (∑ i, (counts i : ℚ)^2) - (n : ℚ) * (c : ℚ)^2 := by
    exact_mod_cast gapZ
  have denom : 0 < (n : ℚ) * c := by positivity
  have capQ : (n : ℚ) * c ≤ (n : ℚ) * K :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by positivity)
  calc
    (2 : ℚ) / ((n : ℚ) * K) ≤ 2 / ((n : ℚ) * c) :=
      div_le_div_of_nonneg_left (by norm_num) denom capQ
    _ ≤ ((∑ i, (counts i : ℚ)^2) - (n : ℚ) * (c : ℚ)^2) / ((n : ℚ) * c) :=
      div_le_div_of_nonneg_right gapQ (le_of_lt denom)
    _ = _ := by
      field_simp

/-- A copied bit with its source inside a dyadic lookback is independent
of the starting raw prefix, even if that prefix is off alignment. -/
theorem dyadic_bit_ignores_base (start u shift bit width : ℕ)
    (inside : shift + bit < width) :
    ((start * 2^width + u) / 2^(shift+bit)) % 2 = ((u / 2^shift) / 2^bit) % 2 := by
  have widthEq : width = shift + bit + 1 + (width - (shift + bit + 1)) := by omega
  let tail := 2^(width - (shift + bit + 1))
  have base : start * 2^width = 2^(shift + bit) * (2 * (start * tail)) := by
    conv_lhs => rw [widthEq, pow_add, pow_succ]
    change start * (2^(shift + bit) * 2 * tail) = _
    ring
  have hp : 0 < 2^(shift+bit) := by positivity
  rw [base, Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_div_eq_div_mul, ← pow_add]
  omega

end PEqualNP.Research.PrefixFibrePotential

#print axioms PEqualNP.Research.PrefixFibrePotential.squared_deviation
#print axioms PEqualNP.Research.PrefixFibrePotential.unequal_gap
#print axioms PEqualNP.Research.PrefixFibrePotential.normalized_unequal_gap
#print axioms PEqualNP.Research.PrefixFibrePotential.dyadic_bit_ignores_base
