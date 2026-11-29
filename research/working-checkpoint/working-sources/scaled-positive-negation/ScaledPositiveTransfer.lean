import ScaledPositiveScore
import AffineShiftInputs

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open BinaryWeights (RelativeApproximatesOn)
open MonotoneReal (binary affine_shift_input_real)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_nonlinearGates)

variable {c m r h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

/-- Scaling successive copies keeps the relative score gap at every interval. -/
theorem scaled_positive_separator (B : PartiteMarkedBoard (pairs N m) h)
    (rPos : 0 < r) (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (legal : (↥(matchingCopies r B.board) → ℝ) → Prop)
    (endpointLegal : ∀ t, legal (positivePrefixWeight B r t))
    (activeLegal : ∀ j x, legal (positiveActiveWeight B r j x))
    (budget : C.IntervalBudget legal r)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c)
    (approx : RelativeApproximatesOn (matchingCopies r B.board) legal
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨j,D,dCount,dOutput,pinned⟩ := InternalNot.exists_pinned_legal_box C legal budget
    (positivePrefixWeight B r) (positivePrefixWeight_mono B r) endpointLegal
  let σ := positiveActiveWires B r j
  let D' := specializeAffine D σ
  let H := r*B.q
  let scale : ℝ := (positiveCopyScale H j : ℝ)
  let η : ℝ := 1/200
  have HPos : 0 < H := Nat.mul_pos rPos B.qPos
  have scaleNonneg : 0 ≤ scale := Nat.cast_nonneg _
  have etaNonneg : 0 ≤ η := by dsimp only [η]; norm_num
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  obtain ⟨v,R,extra,shift⟩ := affine_shift_input_real E 1 scale scaleNonneg
  have value (x : Test N m → Bool) :
      R.eval (binary x) R.output = InternalNot.eval C (positiveActiveWeight B r j x) C.output := by
    obtain ⟨below,above⟩ := positiveActiveWeight_between B r j x
    rw [shift, same]
    have proj := specializeAffine_eval D σ (fun i => 1+scale*binary x i) D.output
    change AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output = _ at proj
    change AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output = _
    rw [proj]
    change AffineMonotone.eval D (positiveActiveWeight B r j x) D.output = _
    rw [← dOutput]
    exact pinned _ below above D.output
  let mass := scaledPrefixMass H (collisionPairCount N) j
  let high := (1-η)*mass
  let low := (1+η)*(mass-scale*(c : ℝ))
  have strict : 2*η*mass < scale*(c : ℝ) := scaledPrefixMass_margin H (collisionPairCount N) c j HPos cPos small
  have margins : low < high := by
    have cNonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have slack : 0 ≤ η*(scale*(c : ℝ)) := mul_nonneg etaNonneg (mul_nonneg scaleNonneg cNonneg)
    dsimp only [low, high]
    nlinarith only [strict, slack]
  let θ := (high+low)/2
  refine ⟨v+1, R.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (activeLegal j x))).1 yes
    have accepts : θ ≤ R.eval (binary x) R.output := by
      rw [value x]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans cap
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (activeLegal j x))).2 no
    rw [balanced_color_deficit cPos] at cap
    have rejects : R.eval (binary x) R.output < θ := by
      rw [value x]
      exact cap.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite.Collision
