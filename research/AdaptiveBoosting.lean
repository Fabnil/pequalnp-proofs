import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FiniteBoosting

private theorem scalar_bound (γ : ℝ) (γ_nonneg : 0 ≤ γ) :
    Real.cosh γ - γ * Real.sinh γ ≤ Real.exp (-(γ^2) / 2) := by
  let F (t : ℝ) := Real.cosh t - t * Real.sinh t + t ^ 2 / 2
  have derivative (t : ℝ) : HasDerivAt F (t * (1 - Real.cosh t)) t := by
    have idDerivative : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    convert ((Real.hasDerivAt_cosh t).sub (idDerivative.mul (Real.hasDerivAt_sinh t))).add
      ((idDerivative.pow 2).div_const 2) using 1
    norm_num
    ring
  have decreasing : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (derivative t).continuousAt.continuousWithinAt
    · exact fun t _ => (derivative t).differentiableAt.differentiableWithinAt
    · intro t interior
      have nonneg : 0 ≤ t := interior_subset interior
      rw [(derivative t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr (Real.one_le_cosh _))
  have below := decreasing (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr γ_nonneg) γ_nonneg
  have atZero : F 0 = 1 := by norm_num [F]
  rw [atZero] at below
  dsimp [F] at below
  exact (show Real.cosh γ - γ * Real.sinh γ ≤ -(γ^2) / 2 + 1 by linarith).trans
    (Real.add_one_le_exp _)

private def signed (correct : Bool) : ℝ := if correct then 1 else -1

private theorem finite_mgf {X : Type} [Fintype X] (q : X → ℝ) (s : X → Bool)
    (γ : ℝ) (norm : (∑ x, q x) = 1) (positive : 0 < γ)
    (bias : γ ≤ ∑ x, q x * signed (s x)) :
    (∑ x, q x * Real.exp (-γ * signed (s x))) ≤ Real.exp (-(γ^2)/2) := by
  have tilt (x : X) : Real.exp (-γ * signed (s x)) = Real.cosh γ - signed (s x) * Real.sinh γ := by
    by_cases h : s x <;> simp [signed, h, Real.cosh_eq, Real.sinh_eq] <;> ring
  calc
    (∑ x, q x * Real.exp (-γ * signed (s x))) =
        Real.cosh γ - (∑ x, q x * signed (s x)) * Real.sinh γ := by
      simp only [tilt, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, norm, one_mul]
    _ ≤ Real.cosh γ - γ * Real.sinh γ := sub_le_sub_left
      (mul_le_mul_of_nonneg_right bias (Real.sinh_nonneg_iff.mpr positive.le)) _
    _ ≤ _ := scalar_bound γ positive.le

private def margin {X H : Type} (s : H → X → Bool) (hs : List H) (x : X) : ℝ :=
  (hs.map fun h => signed (s h x)).sum

private theorem potential_bound {X H : Type} [Fintype X] [Nonempty X]
    (s : H → X → Bool) (γ : ℝ) (positive : 0 < γ)
    (weak : ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
      ∃ h, γ ≤ ∑ x, q x * signed (s h x)) :
    ∀ m : ℕ, ∃ hs : List H, hs.length = m ∧
      (∑ x, Real.exp (-γ * margin s hs x)) ≤ (Fintype.card X : ℝ) * Real.exp (-(m : ℝ) * γ^2/2) := by
  classical
  intro m
  induction m with
  | zero =>
    exact ⟨[], rfl, by simp [margin]⟩
  | succ m ih =>
    obtain ⟨hs, length, previous⟩ := ih
    let wt (x : X) := Real.exp (-γ * margin s hs x)
    let total := ∑ x, wt x
    have totalPos : 0 < total := Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
    let q (x : X) := wt x / total
    have qNonneg (x : X) : 0 ≤ q x := div_nonneg (Real.exp_pos _).le totalPos.le
    have qMass : ∑ x, q x = 1 := by
      simp only [q, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ totalPos.ne'
    obtain ⟨h, agrees⟩ := weak q qNonneg qMass
    have update (x : X) : Real.exp (-γ * margin s (h :: hs) x) =
        total * (q x * Real.exp (-γ * signed (s h x))) := by
      simp only [margin, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
      change _ = total * (wt x / total * Real.exp (-γ * signed (s h x)))
      rw [← mul_assoc, mul_comm total, div_mul_cancel₀ _ totalPos.ne']
      exact mul_comm _ _
    refine ⟨h :: hs, by simp [length], ?_⟩
    calc
      (∑ x, Real.exp (-γ * margin s (h :: hs) x)) =
          total * ∑ x, q x * Real.exp (-γ * signed (s h x)) := by
        simp only [update, Finset.mul_sum]
      _ ≤ total * Real.exp (-(γ^2)/2) :=
        mul_le_mul_of_nonneg_left (finite_mgf q (s h) γ qMass positive agrees) totalPos.le
      _ ≤ ((Fintype.card X : ℝ) * Real.exp (-(m : ℝ) * γ^2/2)) * Real.exp (-(γ^2)/2) :=
        mul_le_mul_of_nonneg_right previous (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; push_cast; congr 2; ring

private theorem margin_count {X H : Type} (s : H → X → Bool) (hs : List H) (x : X) :
    margin s hs x = 2 * (hs.countP (fun h => s h x) : ℝ) - hs.length := by
  induction hs with
  | nil => simp [margin]
  | cons h hs ih =>
    have step : margin s (h :: hs) x = signed (s h x) + margin s hs x := rfl
    rw [step, ih]
    cases caseH : s h x <;> simp [signed, caseH] <;> ring

/-- Adaptive exponential reweighting turns the weak distributional margin into exact strict
majority on every row, for any round count satisfying the finite exponential bound. -/
theorem strict_majority_of_weak_margin {X H : Type} [Fintype X] [Nonempty X]
    (s : H → X → Bool) (γ : ℝ) (positive : 0 < γ)
    (weak : ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
      ∃ h, γ ≤ ∑ x, q x * (if s h x then (1 : ℝ) else -1))
    (m : ℕ) (budget : (Fintype.card X : ℝ) * Real.exp (-(m : ℝ) * γ^2/2) < 1) :
    ∃ hs : List H, hs.length = m ∧ ∀ x, m < 2 * hs.countP (fun h => s h x) := by
  obtain ⟨hs, length, bound⟩ := potential_bound s γ positive weak m
  refine ⟨hs, length, fun x => ?_⟩
  have pointwise : Real.exp (-γ * margin s hs x) ≤ ∑ y, Real.exp (-γ * margin s hs y) :=
    Finset.single_le_sum (fun y _ => (Real.exp_pos (-γ * margin s hs y)).le) (Finset.mem_univ x)
  have light := (pointwise.trans bound).trans_lt budget
  have win : 0 < margin s hs x := by
    by_contra! fail
    have exponent_ge_zero : 0 ≤ -γ * margin s hs x :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr positive.le) fail
    exact (not_le_of_gt light) (Real.one_le_exp_iff.mpr exponent_ge_zero)
  rw [margin_count, length] at win
  exact_mod_cast (sub_pos.mp win)

end FiniteBoosting
