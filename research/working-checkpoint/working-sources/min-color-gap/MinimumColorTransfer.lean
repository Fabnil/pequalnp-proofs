import MinProjectedScore
import ReflectedInputCircuit

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- One-sided factor approximation of a minimum on every two-level input. -/
def MinimumFactorApproximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ)
    (base scale factor : ℝ) : Prop :=
  ∀ w, (∀ t, w t = base ∨ w t = base+scale) →
    (∀ b, Satisfies b (perfectCNF B) → F w ≤ factor*weightedScore w (point b)) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) ≤ F w

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open PEqualNP.ResolutionCover
open Polytope (point weightedScore)
open MonotoneReal (binary reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumWeightWires minimumProbe minimumWeightWires_levels)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k m c h s : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

theorem projected_minimum_color_caps (M : PartiteMarkedBoard pairs h)
    (F : (↥M.board → ℝ) → ℝ) (base scale factor : ℝ) (scaleNonneg : 0 ≤ scale) (cPos : 0 < c)
    (approx : MinimumFactorApproximates M.board F base scale factor) (x : U → Bool) :
    let value := F (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x))
    (Feasible pairs x → value ≤ factor*(base*(M.q : ℝ))) ∧
    (ColorObstruction pairs c x → base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c ≤ value) := by
  let w : ↥M.board → ℝ :=
    fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x)
  obtain ⟨upper, lower⟩ := approx w (minimumWeightWires_levels M.mark base scale x)
  constructor
  · intro yes
    obtain ⟨choice, none⟩ := feasible_lostTests_zero pairs x yes
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := upper b valid
    rw [projected_minimum_score M base scale x b valid choice reads, none, Nat.cast_zero,
      mul_zero, add_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [projected_minimum_score M base scale x b valid choice reads] at bound
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (color_lostTests_lower pairs x choice no cPos) scaleNonneg)).trans bound

/-- Reflection converts the minimum gap into the usual monotone separator direction. -/
theorem minimum_color_separator (M : PartiteMarkedBoard pairs h) (C : AffineMonotone.Circuit ↥M.board s)
    (base scale factor : ℝ) (scaleNonneg : 0 ≤ scale) (cPos : 0 < c)
    (gap : factor*(base*(M.q : ℝ)) < base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c)
    (approx : MinimumFactorApproximates M.board (fun w => AffineMonotone.eval C w C.output)
      base scale factor) :
    RealColorSeparates pairs c
      (ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+2*Fintype.card U+2) := by
  let σ := minimumWeightWires M.mark base
  let C' := specializeAffine C σ
  obtain ⟨t,D,size,same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projection (w : U → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D base scale scaleNonneg
  have eval (x : U → Bool) : E.eval (binary x) E.output =
      -(AffineMonotone.eval C (fun j => (σ j).elim id (minimumProbe base scale x)) C.output) := by
    rw [reflects x, projection]
    rfl
  let θ := -(factor*(base*(M.q : ℝ))+(base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c))/2
  refine ⟨v+1, E.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have cap := (projected_minimum_color_caps M _ base scale factor scaleNonneg cPos approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [eval x]
      dsimp only [θ, σ]
      linarith only [cap, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have cap := (projected_minimum_color_caps M _ base scale factor scaleNonneg cPos approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [eval x]
      dsimp only [θ, σ]
      linarith only [cap, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite
