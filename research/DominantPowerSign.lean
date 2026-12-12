import Mathlib

open scoped BigOperators

namespace DominantPowerSign

/-- For bounded signed integer coefficients, the term with the highest
unique exponent determines the sign when the base exceeds the coefficient
bound times the number of lower terms. -/
theorem positive_of_dominant_term {ι : Type*} (s : Finset ι)
    (coefficient : ι → ℤ) (exponent : ι → ℕ)
    {base bound lead : ℤ} {n : ℕ}
    (hb : 1 ≤ base) (hbound : 0 ≤ bound) (hlead : 0 < lead)
    (hgap : (s.card : ℤ) * bound < base)
    (hc : ∀ i ∈ s, |coefficient i| ≤ bound)
    (he : ∀ i ∈ s, exponent i ≤ n) :
    0 < lead * base ^ (n + 1) +
      ∑ i ∈ s, coefficient i * base ^ exponent i := by
  have hb0 : 0 < base := by omega
  have habs : |∑ i ∈ s, coefficient i * base ^ exponent i| ≤
      (s.card : ℤ) * bound * base ^ n := by
    calc
      |∑ i ∈ s, coefficient i * base ^ exponent i| ≤
          ∑ i ∈ s, |coefficient i * base ^ exponent i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, bound * base ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (pow_nonneg hb0.le _)]
        exact mul_le_mul (hc i hi) (pow_le_pow_right₀ hb (he i hi))
          (pow_nonneg hb0.le _) hbound
      _ = (s.card : ℤ) * bound * base ^ n := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsmall : (s.card : ℤ) * bound * base ^ n < base ^ (n + 1) := by
    rw [pow_succ, mul_comm (base ^ n) base]
    exact mul_lt_mul_of_pos_right hgap (pow_pos hb0 _)
  have hle : base ^ (n + 1) ≤ lead * base ^ (n + 1) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ lead by omega)
        (pow_nonneg hb0.le (n + 1))
  linarith only [(abs_le.mp habs).1, hsmall, hle]

end DominantPowerSign
