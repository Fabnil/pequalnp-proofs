import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.CircuitLowerBounds.FiniteMomentRepair

open scoped BigOperators

private theorem sum_div_by {X : Type*} [Fintype X] (f : X → ℝ) (d : ℝ) :
    (∑ x, f x / d) = (∑ x, f x) / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Repair the moments of a finite law in bounded, orthonormal, mean-zero
    coordinates. The conclusion controls the amount of mixing needed. -/
theorem exists_zero_moments {X I : Type*} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (p : X → ℝ) (f : I → X → ℝ) (B : ℝ)
    (p_nonneg : ∀ x, 0 ≤ p x) (p_mass : ∑ x, p x = 1)
    (B_nonneg : 0 ≤ B) (bounded : ∀ i x, |f i x| ≤ B)
    (centered : ∀ i, ∑ x, f i x = 0)
    (orthogonal : ∀ i j, ∑ x, f i x * f j x =
      if i = j then (Fintype.card X : ℝ) else 0) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 ∧
      (∀ i, ∑ x, q x * f i x = 0) ∧
      ∀ x, p x ≤ (1 + B * ∑ i, |∑ y, p y * f i y|) * q x := by
  classical
  let n : ℝ := Fintype.card X
  let moment (i : I) := ∑ x, p x * f i x
  let a := B * ∑ i, |moment i|
  let adjust (x : X) := ∑ i, moment i * f i x
  let extra (x : X) := (a - adjust x) / n
  have npos : 0 < n := by
    change 0 < (Fintype.card X : ℝ)
    exact_mod_cast Fintype.card_pos (α := X)
  have apos : 0 ≤ a := mul_nonneg B_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have denom : 0 < 1 + a := by linarith
  have upper (x : X) : adjust x ≤ a := by
    calc
      adjust x ≤ ∑ i, B * |moment i| := by
        apply Finset.sum_le_sum
        intro i _
        calc
          moment i * f i x ≤ |moment i * f i x| := le_abs_self _
          _ = |moment i| * |f i x| := abs_mul _ _
          _ ≤ |moment i| * B := mul_le_mul_of_nonneg_left (bounded i x) (abs_nonneg _)
          _ = B * |moment i| := mul_comm _ _
      _ = a := by simp only [a, Finset.mul_sum]
  have extra_nonneg (x : X) : 0 ≤ extra x := div_nonneg (sub_nonneg.mpr (upper x)) npos.le
  have adjust_sum : ∑ x, adjust x = 0 := by
    simp only [adjust]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, centered, mul_zero, Finset.sum_const_zero]
  have extra_sum : ∑ x, extra x = a := by
    simp only [extra, sum_div_by, Finset.sum_sub_distrib, adjust_sum, sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * a / n = a
    field_simp
  have adjust_moment (j : I) : ∑ x, adjust x * f j x = n * moment j := by
    simp only [adjust, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, orthogonal]
    change ∑ i, moment i * (if i = j then n else 0) = n * moment j
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have extra_moment (j : I) : ∑ x, extra x * f j x = -moment j := by
    calc
      _ = (∑ x, (a - adjust x) * f j x) / n := by
        rw [← sum_div_by]
        apply Finset.sum_congr rfl
        intro x _
        simp only [extra]
        ring
      _ = -moment j := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, centered, mul_zero,
          adjust_moment, zero_sub]
        field_simp
  let q (x : X) := (p x + extra x) / (1 + a)
  refine ⟨q, fun x => div_nonneg (add_nonneg (p_nonneg x) (extra_nonneg x)) denom.le, ?_, ?_, ?_⟩
  · simp only [q, sum_div_by, Finset.sum_add_distrib, p_mass, extra_sum, div_self denom.ne']
  · intro i
    calc
      _ = (∑ x, (p x + extra x) * f i x) / (1 + a) := by
        rw [← sum_div_by]
        apply Finset.sum_congr rfl
        intro x _
        simp only [q]
        ring
      _ = 0 := by
        simp only [add_mul, Finset.sum_add_distrib, extra_moment]
        change (moment i + -moment i) / (1 + a) = 0
        simp
  · intro x
    change p x ≤ (1 + a) * ((p x + extra x) / (1 + a))
    rw [mul_comm, div_mul_cancel₀ _ denom.ne']
    linarith [extra_nonneg x]

end PEqualNP.CircuitLowerBounds.FiniteMomentRepair
