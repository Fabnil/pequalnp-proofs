import Mathlib

open Finset

namespace FractionalMomentWeight

variable {X I : Type*} [Fintype X] [Fintype I]

def score (features : I → X → ℝ) (weights : I → ℝ) (x : X) : ℝ :=
  ∑ i, weights i * features i x

/-- A labelled vertex separated at unit margin from the sign hyperplane
has large total weight if a fractional perturbation moves one label by
one and barely moves every moment. -/
theorem weight_from_perturbation (features : I → X → ℝ) (weights : I → ℝ)
    (z : X → Bool) (v : X → ℝ) (ε : ℝ) (probe : X)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hsep : ∀ x, if z x then 1 ≤ score features weights x
      else score features weights x ≤ -1)
    (hprobe : v probe = if z probe then 0 else 1)
    (herr : ∀ i, |∑ x, features i x * (((if z x then 1 else 0) : ℝ) - v x)| ≤ ε) :
    1 ≤ (∑ i, |weights i|) * ε := by
  classical
  let diff (x : X) : ℝ := (if z x then 1 else 0) - v x
  have hnonneg (x : X) : 0 ≤ score features weights x * diff x := by
    have hx := hsep x
    obtain ⟨hl, hr⟩ := hv x
    cases hz : z x <;> simp [diff, hz] at hx ⊢ <;> nlinarith
  have hp : 1 ≤ score features weights probe * diff probe := by
    have h := hsep probe
    cases hz : z probe <;> simp [diff, hz, hprobe] at h ⊢ <;> linarith
  calc
    1 ≤ ∑ x, score features weights x * diff x :=
      hp.trans (single_le_sum (fun x _ ↦ hnonneg x) (mem_univ probe))
    _ = ∑ i, weights i * (∑ x, features i x * diff x) := by
      unfold score
      simp_rw [sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ i, |weights i| * ε := by
      apply sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

/-- Doubling along T successive stages amplifies the initial defect. -/
theorem doubling (T : ℕ) (x : ℕ → ℝ)
    (hstep : ∀ t < T, x (t+1) = x t + x t) :
    x T = 2 ^ T * x 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [hstep T (Nat.lt_succ_self T), ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)), pow_succ]
    ring

end FractionalMomentWeight
