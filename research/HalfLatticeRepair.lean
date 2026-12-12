import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MomentRepair

private theorem component_bound (g u z K : ℤ) (approx : |2*u-g| ≤ 2*K) :
    |g| ≤ 2*|u+z*g|+2*K := by
  have odd_ge_one : 1 ≤ |2*z+1| := by
    by_cases nonneg : 0 ≤ 2*z+1
    · rw [abs_of_nonneg nonneg]
      omega
    · rw [abs_of_nonpos (le_of_not_ge nonneg)]
      omega
  calc
    |g| ≤ |(2*z+1)*g| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) odd_ge_one
    _ = |2*(u+z*g)+(g-2*u)| := by congr 1; ring
    _ ≤ |2*(u+z*g)|+|g-2*u| := abs_add_le _ _
    _ ≤ 2*|u+z*g|+2*K := by
      rw [abs_mul, abs_sub_comm g]
      norm_num
      exact approx

/-- Every integral point on the line through a rounded half-kernel vector remains far from zero. -/
theorem rounded_half_lattice_lower_bound {X : Type*} [Fintype X]
    (g u : X → ℤ) (z K : ℤ) (approx : ∀ x, |2*u x-g x| ≤ 2*K) :
    (∑ x, |g x|) ≤ 2*(∑ x, |u x+z*g x|) + 2*K*(Fintype.card X : ℤ) := by
  calc
    _ ≤ ∑ x, (2*|u x+z*g x|+2*K) := Finset.sum_le_sum fun x _ => component_bound _ _ _ _ (approx x)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

private def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Change in the number of ones in each Boolean fiber. -/
def fiber_changes {X Y : Type*} [Fintype Y] (before after : X × Y → Bool) (x : X) : ℤ :=
  ∑ y, (bit (after (x,y)) - bit (before (x,y)))

/-- The sum of the changes in absolute fiber counts is bounded by the true number of flips. -/
theorem fiber_changes_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (before after : X × Y → Bool) :
    (∑ x, |fiber_changes before after x|) ≤
      (∑ xy : X × Y, if before xy ≠ after xy then (1 : ℤ) else 0) := by
  have point (xy : X × Y) : |bit (after xy) - bit (before xy)| =
      if before xy ≠ after xy then (1 : ℤ) else 0 := by
    cases he : before xy <;> cases hf : after xy <;> norm_num [bit, he, hf]
  calc
    _ ≤ ∑ x, ∑ y, |bit (after (x,y)) - bit (before (x,y))| := Finset.sum_le_sum fun x _ =>
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [point, Fintype.sum_prod_type]

/-- A rank-one integer kernel certificate gives a lower bound on every Boolean repair realizing the
specified aggregate, even when the fractional correction is small in every coordinate. -/
theorem boolean_repair_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (before after : X × Y → Bool) (g u : X → ℤ) (K : ℤ)
    (approx : ∀ x, |2*u x-g x| ≤ 2*K)
    (fiber : ∃ z : ℤ, ∀ x, fiber_changes before after x = u x+z*g x) :
    (∑ x, |g x|) ≤
      2*(∑ xy : X × Y, if before xy ≠ after xy then (1 : ℤ) else 0) +
        2*K*(Fintype.card X : ℤ) := by
  obtain ⟨z, affine⟩ := fiber
  have lower := rounded_half_lattice_lower_bound g u z K approx
  simp_rw [← affine] at lower
  have bound := fiber_changes_bound before after
  omega

end MomentRepair
