import Mathlib

/-!
The projection certificate for encoding closed independent sets by strict
threshold signs. The construction of the integer matrix data by Cramer's
rule and the estimates on its bit complexity are in ClosedSetThresholdCode.md.
-/

namespace ClosedSetThresholdCode

open Finset

variable {X J : Type*} [Fintype X] [Fintype J]

/-- A point in the closed cone of signs `s`, with coefficients certifying that
the displacement from `u` is normal to that cone. The zero set is named `S`. -/
structure Certificate (v : X → J → ℝ) (u : J → ℝ) (s : X → ℝ)
    (S : Set X) (p : J → ℝ) (a : X → ℝ) : Prop where
  unit : ∀ x, s x * s x = 1
  feasible : ∀ x, 0 ≤ s x * (∑ j, v x j * p j)
  normal : ∀ j, u j - p j = ∑ x, a x * v x j
  sign : ∀ x, a x * s x ≤ 0
  supported : ∀ x, x ∉ S → a x = 0
  zero_set : ∀ x, x ∈ S ↔ ∑ j, v x j * p j = 0

variable {v : X → J → ℝ} {u p q : J → ℝ} {s a b : X → ℝ} {S T : Set X}

theorem Certificate.normal_inequality (c : Certificate v u s S p a)
    (hq : ∀ x, 0 ≤ s x * (∑ j, v x j * q j)) :
    ∑ j, (u j - p j) * (q j - p j) ≤ 0 := by
  simp_rw [c.normal, sum_mul]
  rw [sum_comm]
  apply sum_nonpos
  intro x _
  have hzero : a x * (∑ j, v x j * p j) = 0 := by
    by_cases h : x ∈ S
    · rw [(c.zero_set x).mp h, mul_zero]
    · rw [c.supported x h, zero_mul]
  calc
    ∑ j, a x * v x j * (q j - p j)
        = a x * (∑ j, v x j * q j) - a x * (∑ j, v x j * p j) := by
          simp_rw [mul_sub, mul_assoc, sum_sub_distrib, mul_sum]
    _ = (a x * s x) * (s x * (∑ j, v x j * q j)) := by
          rw [hzero, sub_zero, mul_assoc, ← mul_assoc (s x) (s x), c.unit x, one_mul]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (c.sign x) (hq x)

/-- Two certificates with the same anchor and same labels must have the
same projected point, hence also the same encoded set. -/
theorem Certificate.unique (c : Certificate v u s S p a)
    (d : Certificate v u s T q b) : p = q ∧ S = T := by
  have hs : ∑ j, (q j - p j)^2 ≤ 0 := by
    have h := add_nonpos (c.normal_inequality d.feasible) (d.normal_inequality c.feasible)
    rw [← sum_add_distrib] at h
    refine le_trans ?_ h
    apply sum_le_sum
    intro j _
    exact le_of_eq (by ring)
  have he : p = q := by
    funext j
    have h : (q j - p j)^2 ≤ 0 :=
      le_trans (single_le_sum (f := fun i ↦ (q i - p i)^2)
        (fun i _ ↦ sq_nonneg _) (mem_univ j)) hs
    nlinarith
  refine ⟨he, ?_⟩
  ext x
  rw [c.zero_set, d.zero_set, he]

/-- If the main score is nonzero, a strict multiplicative gap preserves its
sign. This applies pointwise after integer denominators have been cleared. -/
theorem large_multiplier (m r l : ℤ) (hm : |l| < m) (hr : r ≠ 0) :
    (0 < m * r + l ↔ 0 < r) ∧ m * r + l ≠ 0 := by
  have hm' : 0 < m := lt_of_le_of_lt (abs_nonneg l) hm
  have hl : -m < l ∧ l < m := abs_lt.mp hm
  rcases lt_or_gt_of_ne hr with hr' | hr'
  · have h : r ≤ -1 := by omega
    have h' := mul_le_mul_of_nonneg_left h hm'.le
    constructor <;> omega
  · have h : 1 ≤ r := hr'
    have h' := mul_le_mul_of_nonneg_left h hm'.le
    constructor <;> omega

end ClosedSetThresholdCode

namespace ClosedSetThresholdCode

open Finset Matrix

variable {I K F : Type*} [Fintype I] [Fintype K] [Field F]

/-- The quadratic obstruction in Section 4. In the binary application,
subtraction translates every sampled point by XOR with the outsider.
The diagonal of h₂ follows from h₁ because Boolean entries are idempotent.
The constant, linear and quadratic equations suffice over every field. -/
theorem quadratic_moment_rank (X : Matrix I K F) (x : I → F)
    (h₀ : ∑ _t : K, (1 : F) = 1)
    (h₁ : ∀ i, ∑ t, X i t = x i)
    (h₂ : ∀ i j, ∑ t, X i t * X j t = x i * x j) :
    let Y : Matrix I K F := Matrix.of (fun i t ↦ X i t - x i)
    Y * Y.transpose = 0 ∧ 2 * Y.rank ≤ Fintype.card K := by
  intro Y
  have h : Y * Y.transpose = 0 := by
    ext i j
    change ∑ t, (X i t - x i) * (X j t - x j) = 0
    have hc : ∑ _t : K, x i * x j = x i * x j := by
      simpa only [mul_sum, mul_one] using congrArg (fun z ↦ (x i * x j) * z) h₀
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    rw [h₂, ← sum_mul, h₁, ← mul_sum, h₁, hc]
    ring
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  rw [Matrix.rank_transpose, ← two_mul] at hr
  exact ⟨h, hr⟩

end ClosedSetThresholdCode
