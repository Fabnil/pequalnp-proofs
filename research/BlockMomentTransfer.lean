import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PEqualNP.CircuitLowerBounds.BlockMomentTransfer

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The expectation with respect to finite weights. -/
def expect (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

/-- The real indicator of the exceptional set. -/
def bad (E : Ω → Bool) (x : Ω) : ℝ := if E x then 1 else 0

private theorem expect_add (w f g : Ω → ℝ) :
    expect w (fun x ↦ f x + g x) = expect w f + expect w g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

private theorem expect_sub (w f g : Ω → ℝ) :
    expect w (fun x ↦ f x - g x) = expect w f - expect w g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

private theorem expect_mono (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : expect w f ≤ expect w g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw x)

private theorem abs_expect_le (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    |expect w f| ≤ expect w (fun x ↦ |f x|) := by
  unfold expect
  calc
    _ ≤ ∑ x, |w x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hw x)]

private theorem abs_expect_mul_le (w u v : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : expect w (fun x ↦ (u x)^2) ≤ a^2)
    (hv : expect w (fun x ↦ (v x)^2) ≤ b^2) :
    |expect w (fun x ↦ u x * v x)| ≤ a * b := by
  have hCauchy :
      (expect w (fun x ↦ u x * v x))^2 ≤
        expect w (fun x ↦ (u x)^2) * expect w (fun x ↦ (v x)^2) := by
    unfold expect
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun x _ ↦ mul_nonneg (hw x) (sq_nonneg (u x)))
      (fun x _ ↦ mul_nonneg (hw x) (sq_nonneg (v x)))
      (fun x _ ↦ le_of_eq (by ring))
  have hv₀ : 0 ≤ expect w (fun x ↦ (v x)^2) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg (v x))
  have hSq := hCauchy.trans (mul_le_mul hu hv hv₀ (sq_nonneg a))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp
  simpa only [sq_abs, mul_pow] using hSq

/-- The error under the new measure is controlled by two second moments
and the mass of the exceptional set. -/
theorem expect_error_le (ν F Q R : Ω → ℝ) (E : Ω → Bool) (a : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hνsum : ∑ x, ν x = 1) (ha : 0 ≤ a)
    (hF : ∀ x, |F x| ≤ 1)
    (hClean : ∀ x, E x = false → |F x - R x| ≤ |Q x|)
    (hMass : expect ν (bad E) ≤ a^2)
    (hQ : expect ν (fun x ↦ (Q x)^2) ≤ a^2)
    (hR : expect ν (fun x ↦ (R x)^2) ≤ (1 + 2*a)^2) :
    expect ν (fun x ↦ |F x - R x|) ≤ 2*a + 3*a^2 := by
  have hOne : expect ν (fun _ ↦ (1 : ℝ)^2) ≤ 1^2 := by
    simp [expect, hνsum]
  have hQAbs : expect ν (fun x ↦ |Q x|) ≤ a := by
    have h := abs_expect_mul_le ν (fun _ ↦ (1 : ℝ)) (fun x ↦ |Q x|) hν
      zero_le_one ha hOne (by simpa only [sq_abs] using hQ)
    simpa only [one_mul] using (le_abs_self _).trans h
  have hBadSq : expect ν (fun x ↦ (bad E x)^2) ≤ a^2 := by
    have h : (fun x ↦ (bad E x)^2) = bad E := by
      funext x
      cases hEx : E x <;> simp [bad, hEx]
    rwa [h]
  have hRBad : expect ν (fun x ↦ bad E x * |R x|) ≤ a * (1 + 2*a) := by
    have h := abs_expect_mul_le ν (bad E) (fun x ↦ |R x|) hν (b := 1 + 2*a) ha
      (by linarith) hBadSq (by simpa only [sq_abs] using hR)
    exact (le_abs_self _).trans h
  have hPointwise (x : Ω) :
      |F x - R x| ≤ |Q x| + bad E x + bad E x * |R x| := by
    cases hEx : E x
    · simpa [bad, hEx] using hClean x hEx
    · have hTriangle : |F x - R x| ≤ |F x| + |R x| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (F x) 0 (R x)
      simp only [bad, hEx, ite_true, one_mul]
      linarith [hF x, abs_nonneg (Q x)]
  calc
    _ ≤ expect ν (fun x ↦ |Q x| + bad E x + bad E x * |R x|) :=
      expect_mono ν hν hPointwise
    _ = expect ν (fun x ↦ |Q x|) + expect ν (bad E) +
        expect ν (fun x ↦ bad E x * |R x|) := by rw [expect_add, expect_add]
    _ ≤ a + a^2 + a * (1 + 2*a) := add_le_add (add_le_add hQAbs hMass) hRBad
    _ = _ := by ring

/-- Moment matching transfers an expectation bound from the reference
measure to the new measure. All three required matching moments are explicit. -/
theorem transfer (μ ν F Q R : Ω → ℝ) (E : Ω → Bool) (a : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hνsum : ∑ x, ν x = 1)
    (ha : 0 ≤ a) (hF : ∀ x, |F x| ≤ 1)
    (hClean : ∀ x, E x = false → R x = F x * (1 - Q x))
    (hMass : expect ν (bad E) ≤ a^2)
    (hQmatch : expect ν (fun x ↦ (Q x)^2) = expect μ (fun x ↦ (Q x)^2))
    (hQ : expect μ (fun x ↦ (Q x)^2) ≤ a^2)
    (hRmatch : expect ν (fun x ↦ (R x)^2) = expect μ (fun x ↦ (R x)^2))
    (hR : expect μ (fun x ↦ (R x)^2) ≤ (1 + 2*a)^2)
    (hMatch : expect ν R = expect μ R)
    (hApprox : expect μ (fun x ↦ |F x - R x|) ≤ 2*a) :
    expect ν (fun x ↦ |F x - R x|) ≤ 2*a + 3*a^2 ∧
      |expect ν F - expect μ F| ≤ 4*a + 3*a^2 := by
  have hCleanBound (x : Ω) (hEx : E x = false) : |F x - R x| ≤ |Q x| := by
    rw [hClean x hEx, show F x - F x * (1 - Q x) = F x * Q x by ring, abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hF x) (abs_nonneg (Q x))
  have hTransfer := expect_error_le ν F Q R E a hν hνsum ha hF hCleanBound hMass
    (hQmatch.trans_le hQ) (hRmatch.trans_le hR)
  refine ⟨hTransfer, ?_⟩
  let D : Ω → ℝ := fun x ↦ F x - R x
  have hDiff : expect ν F - expect μ F = expect ν D - expect μ D := by
    simp only [D, expect_sub, hMatch]
    ring
  rw [hDiff]
  calc
    _ ≤ |expect ν D| + |expect μ D| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (expect ν D) 0 (expect μ D)
    _ ≤ (2*a + 3*a^2) + 2*a :=
      add_le_add ((abs_expect_le ν D hν).trans hTransfer)
        ((abs_expect_le μ D hμ).trans hApprox)
    _ = _ := by ring

end

end PEqualNP.CircuitLowerBounds.BlockMomentTransfer
