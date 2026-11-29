import RetainedMinimumScore
import BudgetedAvoidance

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumProbe complementedInputs
  fixedComplementWires fixedComplementWires_eval)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {c m M h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

theorem retained_minimum_caps (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin (2*c) → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (F : (↥B.board → ℝ) → ℝ) (base scale factor : ℝ) (mPos : 0 < m)
    (cPos : 0 < c) (scaleNonneg : 0 ≤ scale)
    (approx : MinimumFactorApproximates B.board F base scale factor) (x : Test N m → Bool) :
    let value := F (retainedBoardWeight B j ignored base scale x)
    (Feasible (pairs N m) x → value ≤ factor*(base*(B.q : ℝ))) ∧
    (ColorObstruction (pairs N m) c x →
      base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ) ≤ value) := by
  obtain ⟨upper, lower⟩ :=
    approx (retainedBoardWeight B j ignored base scale x) (retainedBoardWeight_levels B j ignored base scale x)
  constructor
  · intro yes
    obtain ⟨b, valid, score⟩ := retained_score_zero B j ignored base scale x yes
    simpa only [score] using upper b valid
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    exact (retained_score_lower B j ignored base scale x mPos scaleNonneg cPos b valid no).trans bound

theorem retained_minimum_color_separator (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin (2*c) → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, e.1 ∉ ignored → B.mark (embedTests N j e) ∉ bad)
    (C : AffineMonotone.Circuit (↥B.board ⊕ ↥bad) s) (base scale factor : ℝ)
    (mPos : 0 < m) (cPos : 0 < c) (scaleNonneg : 0 ≤ scale)
    (gap : factor*(base*(B.q : ℝ)) < base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ))
    (approx : MinimumFactorApproximates B.board
      (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) base scale factor) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let σ := retainedBoardWires B j ignored base scale
  let τ := fixedComplementWires σ bad
  let C' := specializeAffine C τ
  let F := fun w => AffineMonotone.eval C (complementedInputs bad w) C.output
  obtain ⟨t,D,size,same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projection (w : Test N m → ℝ) :
      D.eval w D.output = F (fun v => (σ v).elim id w) := by
    rw [same]
    have original := specializeAffine_eval C τ w C.output
    have fixed := retainedBoardWires_constant_on B j ignored base scale bad avoids
    rw [fixedComplementWires_eval σ bad fixed w] at original
    simpa only [F, C', specializeAffine_output] using original
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D base scale scaleNonneg
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = -(F (retainedBoardWeight B j ignored base scale x)) := by
    rw [reflects x, projection]
    rfl
  let θ := -(factor*(base*(B.q : ℝ))+(base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ)))/2
  refine ⟨v+1, E.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have upper := (retained_minimum_caps B j ignored F base scale factor mPos cPos scaleNonneg approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      dsimp only [θ]
      linarith only [upper, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have lower := (retained_minimum_caps B j ignored F base scale factor mPos cPos scaleNonneg approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [value x]
      dsimp only [θ]
      linarith only [lower, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite.Collision
