import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.TruncatedBinomialGuard

def penalty (degree weight : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (degree + 1), (-1 : ℤ)^j * (weight.choose j : ℤ)

theorem penalty_eq (degree weight : ℕ) (heven : Even degree) :
    penalty degree weight = if weight = 0 then 1 else ((weight - 1).choose degree : ℤ) := by
  cases weight with
  | zero =>
    simp only [penalty]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ weight =>
    simp [penalty, Int.alternating_sum_range_choose_eq_choose, heven.neg_one_pow]

theorem penalty_nonneg (degree weight : ℕ) (heven : Even degree) :
    0 ≤ penalty degree weight := by
  rw [penalty_eq _ _ heven]
  split <;> positivity

theorem penalty_eq_zero_iff (degree weight : ℕ) (heven : Even degree) :
    penalty degree weight = 0 ↔ 0 < weight ∧ weight ≤ degree := by
  rw [penalty_eq _ _ heven]
  by_cases hzero : weight = 0
  · simp [hzero]
  simp only [hzero, ite_false, Int.natCast_eq_zero, Nat.choose_eq_zero_iff]
  omega

/-- The strict integer score accepts exactly the tables whose every row has
positive weight at most the even degree. -/
theorem sub_sum_penalty_pos_iff {ι : Type*} (rows : Finset ι)
    (degree : ℕ) (heven : Even degree) (weight : ι → ℕ) :
    0 < 1 - (∑ i ∈ rows, penalty degree (weight i)) ↔
      ∀ i ∈ rows, 0 < weight i ∧ weight i ≤ degree := by
  have hnonneg (i : ι) : 0 ≤ penalty degree (weight i) :=
    penalty_nonneg _ _ heven
  constructor
  · intro h i hi
    apply (penalty_eq_zero_iff _ _ heven).mp
    have hbound := Finset.single_le_sum (fun j _ => hnonneg j) hi
    have h0 := hnonneg i
    omega
  · intro h
    rw [Finset.sum_eq_zero (fun i hi => (penalty_eq_zero_iff _ _ heven).mpr (h i hi))]
    norm_num

end PEqualNP.Research.TruncatedBinomialGuard

#print axioms PEqualNP.Research.TruncatedBinomialGuard.penalty_eq
#print axioms PEqualNP.Research.TruncatedBinomialGuard.sub_sum_penalty_pos_iff
