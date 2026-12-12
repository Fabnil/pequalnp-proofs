import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MomentRepair

/-- The uniform average of a real finite table against a real weight function. -/
noncomputable def weightedAverage {X : Type*} [Fintype X] (w v : X → ℝ) : ℝ :=
  (∑ x, w x * v x) / (Fintype.card X : ℝ)

private theorem abs_weightedAverage_le {X : Type*} [Fintype X] (w v : X → ℝ)
    (w_bound : ∀ x, |w x| ≤ 1) :
    |weightedAverage w v| ≤ (∑ x, |v x|) / (Fintype.card X : ℝ) := by
  have hCard : 0 ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  rw [weightedAverage, abs_div, abs_of_nonneg hCard]
  apply div_le_div_of_nonneg_right _ hCard
  calc
    _ ≤ ∑ x, |w x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |v x| := Finset.sum_le_sum fun x _ => by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (w_bound x) (abs_nonneg (v x))

private theorem weightedAverage_three {X : Type*} [Fintype X] (w V F H E : X → ℝ)
    (α : ℝ) (split : ∀ x, V x = α * F x + H x + E x) :
    weightedAverage w V = α * weightedAverage w F + weightedAverage w H + weightedAverage w E := by
  have sums : (∑ x, w x * V x) = α * (∑ x, w x * F x) + (∑ x, w x * H x) + (∑ x, w x * E x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [split x]; ring
  unfold weightedAverage
  rw [sums, add_div, add_div, mul_div_assoc]

private theorem half_int_abs (z : ℤ) : (1 : ℝ) / 2 ≤ |1 / 2 + (z : ℝ)| := by
  by_cases hz : 0 ≤ z
  · have hz_real : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hneg : z ≤ -1 := by omega
    have hneg_real : (z : ℝ) ≤ -1 := by exact_mod_cast hneg
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A bounded statistic witnesses a macroscopic distance from the integral correction lattice
when the target lies halfway between successive values of its discrete component. -/
theorem projected_halfway_lower_bound {X : Type*} [Fintype X] (w V F H E : X → ℝ)
    (z : ℤ) (C J : ℝ)
    (w_bound : ∀ x, |w x| ≤ 1)
    (split : ∀ x, V x = (1 / 2 + (z : ℝ)) * F x + H x + E x)
    (calibration : |weightedAverage w F| = C / 2)
    (invisible : weightedAverage w H = 0)
    (rounding : |weightedAverage w E| ≤ J) :
    C / 4 - J ≤ (∑ x, |V x|) / (Fintype.card X : ℝ) := by
  have hsignal : (1 / 2 + (z : ℝ)) * weightedAverage w F =
      weightedAverage w V - weightedAverage w E := by
    linarith [weightedAverage_three w V F H E _ split]
  have goal : C / 4 ≤ (∑ x, |V x|) / (Fintype.card X : ℝ) + J := by
    calc
      C / 4 = (1 / 2 : ℝ) * |weightedAverage w F| := by rw [calibration]; ring
      _ ≤ |(1 / 2 + (z : ℝ)) * weightedAverage w F| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (half_int_abs z) (abs_nonneg _)
      _ ≤ |weightedAverage w V| + |weightedAverage w E| := by
        rw [hsignal]
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (weightedAverage w V) (-weightedAverage w E)
      _ ≤ (∑ x, |V x|) / (Fintype.card X : ℝ) + J :=
        add_le_add (abs_weightedAverage_le w V w_bound) rounding
  linarith

end MomentRepair
