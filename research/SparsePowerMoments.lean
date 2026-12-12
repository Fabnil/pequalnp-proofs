import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Vandermonde

open scoped BigOperators

namespace PEqualNP.Research.SparsePowerMoments

variable {K : Type*} [Field K]

/-- A locator satisfying all the unshifted recurrence equations vanishes at
each of the distinct points generating the power sums. -/
theorem locator_at_points {n : ℕ} (points : Fin n → K)
    (distinct : Function.Injective points) (locator : K → K)
    (recurrence : ∀ j : Fin n, (∑ i : Fin n, locator (points i) * points i ^ (j : ℕ)) = 0) :
    ∀ i, locator (points i) = 0 := by
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct recurrence
  exact fun i => congrFun h i

section Binary

variable [CharP K 2]

def moment {n : ℕ} (points coeff : Fin n → K) (j : ℕ) : K :=
  ∑ i, coeff i * points i ^ j

theorem even_moment {n : ℕ} (points coeff : Fin n → K)
    (bits : ∀ i, coeff i ^ 2 = coeff i) (j : ℕ) :
    moment points coeff (2 * j) = (moment points coeff j) ^ 2 := by
  unfold moment
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, bits, ← pow_mul, Nat.mul_comm j 2]

/-- The constant parity moment and the first s odd moments distinguish
binary combinations of at most 2s distinct field elements. -/
theorem coeff_eq_zero_of_odd_moments {n s : ℕ} (points coeff : Fin n → K)
    (distinct : Function.Injective points) (bits : ∀ i, coeff i ^ 2 = coeff i)
    (width : n ≤ 2 * s) (parity : moment points coeff 0 = 0)
    (odd : ∀ j < s, moment points coeff (2 * j + 1) = 0) :
    coeff = 0 := by
  have every (j : ℕ) (hj : j < 2 * s) : moment points coeff j = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h0 : j = 0
      · simpa [h0] using parity
      by_cases even : j % 2 = 0
      · have eqn : 2 * (j / 2) = j := by omega
        have hsmall : j / 2 < j := by omega
        rw [← eqn, even_moment points coeff bits, ih _ hsmall (hsmall.trans hj), zero_pow]
        decide
      · have eqn : 2 * (j / 2) + 1 = j := by omega
        rw [← eqn]
        exact odd _ (by omega)
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
  intro i
  exact every i (i.isLt.trans_le width)

/-- The same sparse uniqueness statement with every moment written out. -/
theorem coeff_eq_zero_of_odd_power_sums {n s : ℕ} (points coeff : Fin n → K)
    (distinct : Function.Injective points) (bits : ∀ i, coeff i ^ 2 = coeff i)
    (width : n ≤ 2 * s) (parity : ∑ i, coeff i = 0)
    (odd : ∀ j < s, ∑ i, coeff i * points i ^ (2 * j + 1) = 0) :
    coeff = 0 :=
  coeff_eq_zero_of_odd_moments points coeff distinct bits width
    (by simpa [moment] using parity) odd

end Binary

end PEqualNP.Research.SparsePowerMoments

#print axioms PEqualNP.Research.SparsePowerMoments.locator_at_points
#print axioms PEqualNP.Research.SparsePowerMoments.even_moment
#print axioms PEqualNP.Research.SparsePowerMoments.coeff_eq_zero_of_odd_moments
#print axioms PEqualNP.Research.SparsePowerMoments.coeff_eq_zero_of_odd_power_sums
