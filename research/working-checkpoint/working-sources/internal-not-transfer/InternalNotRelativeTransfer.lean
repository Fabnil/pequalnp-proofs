import PinOrderBox
import PartiteCopyBox
import InternalNotRelativeParameters

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open MonotoneReal (binary)
open BinaryWeights (RelativeApproximates)
open Assignment (specializeAffine specializeAffine_eval
  specializeAffine_nonlinearGates)

variable {k c m h n r s : ℕ} {N : Fin k → Finset (Fin c)}

/-- One interval of copies can be specialized to an ordinary monotone circuit
without increasing the nonlinear gate count. -/
theorem relative_not_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (bits : C.BooleanNots) (enough : 2^C.notGates.card ≤ n) (η : ℝ)
    (etaNonneg : 0 ≤ η) (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have binaryAt (j : Fin (n+1)) := bits (endpoints j) (copyPrefixWeight_binary B r (ends j))
  obtain ⟨j,D,dCount,dOutput,fixed⟩ := InternalNot.exists_pinned_box C endpoints monotone binaryAt enough
  let lo := ends j.castSucc
  let hi := ends j.succ
  have interval : lo ≤ hi := ordered (by change j.val ≤ j.val+1; omega)
  let σ := copyActiveWires B r lo hi
  let D' := specializeAffine D σ
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = InternalNot.eval C (copyActiveWeight B r lo hi x) C.output := by
    obtain ⟨lower,upper⟩ := copyActiveWeight_between B r lo hi interval x
    rw [same]
    have proj := specializeAffine_eval D σ (binary x) D.output
    change AffineMonotone.eval D' (binary x) D.output = _ at proj
    change AffineMonotone.eval D' (binary x) D.output = _
    rw [proj]
    change AffineMonotone.eval D (copyActiveWeight B r lo hi x) D.output = _
    rw [← dOutput]
    exact fixed _ lower upper D.output
  let mass := (hi.val : ℝ)*(collisionPairCount N : ℝ)
  let deficit := ((hi.val-lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c
  let high := (1-η)*mass
  let low := (1+η)*(mass-deficit)
  have strict : 2*η*mass < deficit := by
    simpa only [mass, deficit, lo, hi, mul_assoc] using gap j
  have nonnegative : 0 ≤ mass := by dsimp only [mass]; positivity
  have deficitPos : 0 < deficit :=
    (mul_nonneg (mul_nonneg (by norm_num) etaNonneg) nonnegative).trans_lt strict
  have margins : low < high := by
    have extra := mul_nonneg etaNonneg deficitPos.le
    dsimp only [high, low]
    nlinarith only [strict, extra]
  let θ := (low+high)/2
  refine ⟨t+1, E.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have cap := (copy_relative_color_caps B r lo hi interval _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans cap
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have cap := (copy_relative_color_caps B r lo hi interval _ η etaNonneg cPos approx x).2 colored
    have below : E.eval (binary x) E.output < θ := by
      rw [value x]
      exact cap.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

end PEqualNP.SparsePartite.Collision
