import PointwiseScoreTransfer

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n s t r : ℕ} {f : (Fin n → Bool) → Bool}

private theorem optimal_error_gap (room : 2^t-1 ≤ maximumDrops f) (positive : 0 < maximumDrops f) :
    ((maximumDrops f : ℝ)+1)*(1-2*exactPointwiseNotError f t)-((2^t-1 : ℕ) : ℝ) =
      ((2^t-1 : ℕ) : ℝ)/(maximumDrops f : ℝ) := by
  have positiveReal : 0 < (maximumDrops f : ℝ) := by exact_mod_cast positive
  unfold exactPointwiseNotError
  rw [Nat.cast_sub room]
  field_simp
  ring

/-- At the exact optimum the strict inequality leaves an inverse-polynomial
margin even when the approximations use a single NOT. -/
theorem sampling_margin_at_optimal_pointwise_error (room : 2^t-1 ≤ maximumDrops f)
    (positive : 0 < maximumDrops f) :
    pointwiseSamplingMargin (maximumDrops f) t (exactPointwiseNotError f t) =
      ((2^t-1 : ℕ) : ℝ)/(4*(maximumDrops f : ℝ)*((maximumDrops f : ℝ)+1)) := by
  have positiveReal : 0 < (maximumDrops f : ℝ) := by exact_mod_cast positive
  unfold pointwiseSamplingMargin
  rw [optimal_error_gap room positive]
  field_simp

/-- Optimal pointwise approximations with nonzero bias produce small
threshold circuits for a score with the true maximum number of drops. -/
theorem bounded_score_of_optimal_pointwise {I : Type*} [Fintype I]
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (error : ∀ X, (∑ i, if F i X = f X then 0 else mass i) ≤ exactPointwiseNotError f t)
    (nonzero : 0 < 2^t-1) (dropBound : 2^t-1 ≤ maximumDrops f)
    (L : ℕ) (samples : (n : ℝ) <
      (L : ℝ)*(pointwiseSamplingMargin (maximumDrops f) t (exactPointwiseNotError f t))^2/4) :
    ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*maximumDrops f+1) ∧
      (∀ X, S X % 2 = (f X).toNat) ∧
      ∀ k, MonotoneComputes (empiricalRankGateBudget L s t) (fun X => decide (k ≤ S X)) := by
  have dPos := nonzero.trans_le dropBound
  have dPosReal : 0 < (maximumDrops f : ℝ) := by exact_mod_cast dPos
  have kPosReal : 0 < ((2^t-1 : ℕ) : ℝ) := by exact_mod_cast nonzero
  have strict : ((2^t-1 : ℕ) : ℝ) < ((maximumDrops f+1 : ℕ) : ℝ)*(1-2*exactPointwiseNotError f t) := by
    apply sub_pos.mp
    simp only [Nat.cast_add,Nat.cast_one]
    rw [optimal_error_gap dropBound dPos]
    exact div_pos kPosReal dPosReal
  apply bounded_score_of_pointwise_error F compiled mass nonneg total _ error ?_ strict L samples
  unfold exactPointwiseNotError
  positivity

/-- At a saturated deterministic negation budget, compiling the exact
rank's thresholds attains the optimum for all lower NOT budgets. -/
theorem optimal_pointwise_of_saturated_exact (compiled : NegationComputes s r f)
    (saturated : maximumDrops f+1 = 2^r) (t : ℕ) :
    ∃ F : PerTargetSeed (maximumDrops f) → (Fin n → Bool) → Bool,
      (∀ i, NegationComputes (perTargetApproxGateBudget (maximumDrops f) (s+r)) t (F i)) ∧
      ∀ X, (∑ i, if F i X = f X then 0 else perTargetUniformMass (maximumDrops f)) ≤
        exactPointwiseNotError f t := by
  have count : 2^r-1 = maximumDrops f := by omega
  let property (d : ℕ) := ∃ F : PerTargetSeed d → (Fin n → Bool) → Bool,
    (∀ i, NegationComputes (perTargetApproxGateBudget d (s+r)) t (F i)) ∧
    ∀ X, (∑ i, if F i X = f X then 0 else perTargetUniformMass d) ≤
      ((d-(2^t-1) : ℕ) : ℝ)/(2*(d : ℝ))
  change property (maximumDrops f)
  exact Eq.mp (congrArg property count) (exact_implies_pointwise compiled t)

end PEqualNP.ResolutionCover.SliceComparator
