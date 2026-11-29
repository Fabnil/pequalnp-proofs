import PoweredCoverScore
import TupleInputCircuit

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open Power (MarkedPowerBoard selectedScore selectedScore_nonneg powered_cover_reads powered_cover_lifts)
open MonotoneReal (binary bitValue tupleBits precompose_tuple_bits)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)
open Polytope (point weightedScore)

variable {k m c h r s : ℕ} {N : Fin k → Finset (Fin c)}

theorem powered_projected_color_caps (M : MarkedPowerBoard (pairs N m) r h)
    (F : (↥M.board → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : RelativeApproximates M.board F η) (x : Test N m → Bool) :
    let value := F (fun t => (markedZeroProjection M.mark t).elim id (binary (tupleBits x)))
    let I := (collisionPairCount N : ℝ)
    (Feasible (pairs N m) x → (1-η)*I^r ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(max 0 (I-CliqueValue.colorDeficit k c))^r) := by
  let y := binary (tupleBits (r := r) x)
  let w : ↥M.board → ℝ := fun t => (markedZeroProjection M.mark t).elim id y
  have bits (t : Fin r → Test N m) : y t = 0 ∨ y t = 1 := by
    change bitValue (tupleBits x t) = 0 ∨ bitValue (tupleBits x t) = 1
    cases tupleBits x t <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedZeroProjection_binary M.mark y bits)
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, score⟩ := powered_cover_lifts M x choice
    change weightedScore w (point b) = (selectedScore x (positive N m choice))^r at score
    have bound := lower b valid
    rw [score, selected_score_eq, zero, Nat.cast_zero, sub_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, score⟩ := powered_cover_reads M x b valid
    change weightedScore w (point b) = (selectedScore x (positive N m choice))^r at score
    rw [score] at bound
    have cap : selectedScore x (positive N m choice) ≤
        max 0 ((collisionPairCount N : ℝ) - CliqueValue.colorDeficit k c) := by
      rw [selected_score_eq]
      exact (sub_le_sub_left (color_lostTests_lower (pairs N m) x choice no cPos) _).trans
        (le_max_right _ _)
    exact bound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (selectedScore_nonneg x (positive N m choice)) cap r)
      (by linarith only [etaNonneg]))

/-- The source bit conjunctions contribute only the shared tuple-input prefix. -/
theorem powered_color_separator (M : MarkedPowerBoard (pairs N m) r h)
    (C : AffineMonotone.Circuit ↥M.board s) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (gap : (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r <
      (1-η)*(collisionPairCount N : ℝ)^r)
    (approx : RelativeApproximates M.board (fun w => AffineMonotone.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget (u^r) C.nonlinearGates.card+2+u+r*u^r) := by
  let low := (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r
  let high := (1-η)*(collisionPairCount N : ℝ)^r
  let θ := (low+high)/2
  let σ := markedZeroProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget ((Fintype.card (Test N m))^r) C.nonlinearGates.card := by
    simpa only [C', Power.card_tuple, specializeAffine_nonlinearGates] using size
  have projection (w : Power.Tuple r (Test N m) → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  obtain ⟨v, E, preSize, preEval⟩ := precompose_tuple_bits (D.withThreshold θ)
  refine ⟨v, E, by omega, ?_, ?_⟩
  · intro x feasible
    rw [preEval x, MonotoneReal.eval_withThreshold, projection]
    have bound := (powered_projected_color_caps M _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ AffineMonotone.eval C
        (fun j => (σ j).elim id (binary (tupleBits x))) C.output :=
      (show θ ≤ high by change low < high at gap; dsimp only [θ]; linarith only [gap]).trans bound
    simp only [MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    rw [preEval x, MonotoneReal.eval_withThreshold, projection]
    have bound := (powered_projected_color_caps M _ η etaNonneg cPos approx x).2 colored
    have below : AffineMonotone.eval C
        (fun j => (σ j).elim id (binary (tupleBits x))) C.output < θ :=
      bound.trans_lt (show low < θ by change low < high at gap; dsimp only [θ]; linarith only [gap])
    simp only [MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

end PEqualNP.SparsePartite.Collision
