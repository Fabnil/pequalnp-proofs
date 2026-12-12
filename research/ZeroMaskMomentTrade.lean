import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ZeroMaskMomentTrade

/-- A binomial finite-difference correction leaves every lower binomial moment unchanged. -/
theorem alternating_binomial_moment (n r : ℕ) (hr : r < n) :
    (∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (n.choose j : ℤ) * (j.choose r : ℤ)) = 0 := by
  let term (j : ℕ) : ℤ := (-1 : ℤ) ^ j * (n.choose j : ℤ) * (j.choose r : ℤ)
  change (∑ j ∈ Finset.range (n + 1), term j) = 0
  have hlen : n + 1 = r + (n - r + 1) := by omega
  rw [hlen, Finset.sum_range_add]
  have hsmall : (∑ j ∈ Finset.range r, term j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [term, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hsmall, zero_add]
  have hterms (j : ℕ) : term (r + j) =
      ((-1 : ℤ) ^ r * (n.choose r : ℤ)) * ((-1 : ℤ) ^ j * ((n - r).choose j : ℤ)) := by
    have hchoose : (n.choose (r + j) : ℤ) * ((r + j).choose r : ℤ) =
        (n.choose r : ℤ) * ((n - r).choose j : ℤ) := by
      exact_mod_cast (by simpa using (Nat.choose_mul (n := n) (k := r + j) (s := r)
        (by omega : r ≤ r + j)))
    unfold term
    rw [pow_add]
    linear_combination (-1 : ℤ) ^ r * (-1 : ℤ) ^ j * hchoose
  simp_rw [hterms, ← Finset.mul_sum]
  rw [Int.alternating_sum_range_choose_of_ne (by omega : n - r ≠ 0), mul_zero]

/-- Applying the signed correction at count zero preserves a binomial moment. -/
theorem correction_preserves_moment (m n r : ℕ) (hn : n ≤ m) (hr : r < n)
    (mass : ℕ → ℚ) :
    (∑ j ∈ Finset.range (m + 1),
      (mass j - mass 0 * ((-1 : ℤ) ^ j * n.choose j : ℤ)) * (j.choose r : ℚ)) =
    ∑ j ∈ Finset.range (m + 1), mass j * (j.choose r : ℚ) := by
  have hsum : (∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * (n.choose j : ℤ) * (j.choose r : ℤ)) = 0 := by
    rw [show m + 1 = (n + 1) + (m - n) by omega, Finset.sum_range_add,
      alternating_binomial_moment n r hr, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    simp [Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + j)]
  have hsumQ : (∑ j ∈ Finset.range (m + 1),
      (((-1 : ℤ) ^ j * n.choose j * j.choose r : ℤ) : ℚ)) = 0 := by
    exact_mod_cast hsum
  have hcorrection : (∑ j ∈ Finset.range (m + 1),
      mass 0 * ((-1 : ℤ) ^ j * n.choose j : ℤ) * (j.choose r : ℚ)) = 0 := by
    calc
      _ = mass 0 * (∑ j ∈ Finset.range (m + 1),
          (((-1 : ℤ) ^ j * n.choose j * j.choose r : ℤ) : ℚ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      _ = 0 := by rw [hsumQ, mul_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, hcorrection, sub_zero]

end PEqualNP.Research.ZeroMaskMomentTrade

#print axioms PEqualNP.Research.ZeroMaskMomentTrade.alternating_binomial_moment
#print axioms PEqualNP.Research.ZeroMaskMomentTrade.correction_preserves_moment
