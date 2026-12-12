import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MomentRepair

private def realBit (b : Bool) : ℝ := if b then 1 else 0

private theorem upper_capacity_identity (b : Bool) (p : ℝ) :
    max 0 ((1 - 2 * realBit b) * p) = max 0 p - realBit b * p := by
  cases b
  · simp [realBit]
  · change max 0 ((1 - 2 * 1) * p) = max 0 p - 1 * p
    have h : (1 : ℝ) - 2 * 1 = -1 := by norm_num
    rw [h, neg_one_mul, one_mul]
    by_cases nonneg : 0 ≤ p
    · rw [max_eq_left (neg_nonpos.mpr nonneg), max_eq_right nonneg, sub_self]
    · have nonpos := le_of_not_ge nonneg
      rw [max_eq_right (neg_nonneg.mpr nonpos), max_eq_left nonpos, zero_sub]

/-- A fractional witness with pointwise slack gives a signed capacity lower bound in
any linear objective whose score is fixed by the moments. Applying it to the opposite
objective gives the matching lower bound in the other direction. -/
theorem flip_capacity_of_interior_witness {X : Type*} [Fintype X] (baseline : X → Bool)
    (p w : X → ℝ) (β : ℝ) (lower : ∀ x, β ≤ w x) (upper : ∀ x, w x ≤ 1 - β)
    (same_score : (∑ x, p x * w x) = ∑ x, p x * (if baseline x then 1 else 0)) :
    β * (∑ x, |p x|) ≤ ∑ x, max 0 ((if baseline x then (-1 : ℝ) else 1) * p x) := by
  have point (x : X) : β * |p x| ≤ max 0 (p x) - w x * p x := by
    by_cases h : 0 ≤ p x
    · rw [abs_of_nonneg h, max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (upper x)) h]
    · have hp := le_of_not_ge h
      rw [abs_of_nonpos hp, max_eq_left hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr (lower x)) (neg_nonneg.mpr hp)]
  have sign (x : X) : (if baseline x then (-1 : ℝ) else 1) = 1 - 2 * realBit (baseline x) := by
    cases h : baseline x <;> norm_num [realBit, h]
  have sums : (∑ x, w x * p x) = ∑ x, realBit (baseline x) * p x := by
    simpa only [mul_comm, realBit] using same_score
  calc
    _ = ∑ x, β * |p x| := Finset.mul_sum _ _ _
    _ ≤ ∑ x, (max 0 (p x) - w x * p x) := Finset.sum_le_sum fun x _ => point x
    _ = ∑ x, (max 0 (p x) - realBit (baseline x) * p x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sums]
    _ = _ := by simp only [sign, upper_capacity_identity]

end MomentRepair
