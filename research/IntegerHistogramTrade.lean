import Mathlib

open Polynomial
open scoped BigOperators

namespace PEqualNP.Research.IntegerHistogramTrade

private noncomputable def euler (p : ℤ[X]) : ℤ[X] := X * derivative p

private theorem coeff_euler (p : ℤ[X]) (j : ℕ) :
    (euler p).coeff j = p.coeff j * (j : ℤ) := by
  cases j with
  | zero => simp [euler, coeff_mul]
  | succ j => simp [euler, coeff_X_mul, coeff_derivative]

private theorem coeff_euler_iterate (p : ℤ[X]) (r j : ℕ) :
    (euler^[r] p).coeff j = p.coeff j * (j : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ, mul_assoc]

private theorem pow_dvd_euler_iterate (q p : ℤ[X]) (n r : ℕ) (h : q ^ n ∣ p) :
    q ^ (n - r) ∣ euler^[r] p := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply', euler, show n - (r + 1) = (n - r) - 1 by omega]
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd ih) X

/-- A polynomial with a sufficiently high-order root at one gives an integer
coefficient vector that cancels the lower power moments. -/
theorem coefficient_power_moment_vanishes (p : ℤ[X]) (n r B : ℕ)
    (hfactor : (1 - X) ^ n ∣ p) (hr : r < n) (hB : p.natDegree ≤ B) :
    (∑ j ∈ Finset.range (B + 1), p.coeff j * (j : ℤ) ^ r) = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_euler_iterate (1 - X) p n r hfactor
  have hroot : (euler^[r] p).eval 1 = 0 := by
    rw [hq, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      zero_pow (by omega : n - r ≠ 0), zero_mul]
  have hdegree : (euler^[r] p).natDegree ≤ B := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_euler_iterate, coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj), zero_mul]
  rw [eval_eq_sum, sum_over_range' _ (fun _ => by simp) (B + 1) (by omega)] at hroot
  simpa only [one_pow, mul_one, coeff_euler_iterate] using hroot

noncomputable def trade (d k : ℕ) : ℤ[X] := (1 - X) ^ (d + 1) * (1 + X) ^ k

private theorem trade_natDegree_le (d k : ℕ) : (trade d k).natDegree ≤ d + 1 + k := by
  have hsub : (1 - X : ℤ[X]).natDegree ≤ 1 := by simpa using natDegree_sub_le (1 : ℤ[X]) X
  have hadd : (1 + X : ℤ[X]).natDegree ≤ 1 := by simp
  calc
    _ ≤ ((1 - X : ℤ[X]) ^ (d + 1)).natDegree + ((1 + X : ℤ[X]) ^ k).natDegree := natDegree_mul_le
    _ ≤ (d + 1) * (1 - X : ℤ[X]).natDegree + k * (1 + X : ℤ[X]).natDegree :=
      Nat.add_le_add natDegree_pow_le natDegree_pow_le
    _ ≤ d + 1 + k := by
      simpa using Nat.add_le_add (Nat.mul_le_mul_left (d + 1) hsub) (Nat.mul_le_mul_left k hadd)

/-- Split the coefficient trade into two natural histograms. One has no zero
entry and the other has exactly one zero entry. Their power sums agree
through degree d, including their common mass. -/
theorem matching_histograms (d k : ℕ) :
    let p : Polynomial ℤ := (1 - Polynomial.X) ^ (d + 1) * (1 + Polynomial.X) ^ k
    ∃ good bad : Fin (d + 1 + k + 1) → ℕ,
      good 0 = 0 ∧ bad 0 = 1 ∧
      (∀ j, good j = (-p.coeff j).toNat ∧ bad j = (p.coeff j).toNat) ∧
      (∀ r ≤ d, (∑ j, good j * j.val ^ r) = ∑ j, bad j * j.val ^ r) := by
  dsimp only
  let p := trade d k
  let good (j : Fin (d + 1 + k + 1)) := (-p.coeff j).toNat
  let bad (j : Fin (d + 1 + k + 1)) := (p.coeff j).toNat
  have hconst : p.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [p, trade]
  refine ⟨good, bad, by simp [good, hconst], by simp [bad, hconst], fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro r hr
  have hmoment := coefficient_power_moment_vanishes p (d + 1) r (d + 1 + k)
    (dvd_mul_right _ _) (by omega) (trade_natDegree_le d k)
  rw [← Fin.sum_univ_eq_sum_range] at hmoment
  have heq : (∑ j, (bad j : ℤ) * (j.val : ℤ) ^ r) =
      ∑ j, (good j : ℤ) * (j.val : ℤ) ^ r := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    convert hmoment using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul]
    exact congrArg (· * (j.val : ℤ) ^ r) (Int.toNat_sub_toNat_neg (p.coeff j))
  exact_mod_cast heq.symm

end PEqualNP.Research.IntegerHistogramTrade

#print axioms PEqualNP.Research.IntegerHistogramTrade.coefficient_power_moment_vanishes
#print axioms PEqualNP.Research.IntegerHistogramTrade.matching_histograms
