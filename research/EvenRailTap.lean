import EvenRailDepth
import ParityWitnessBalanced
import TranscriptTapWeights

namespace PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {b p s t : ℕ}

/-- A calibrated triple on the even rail target has an actual NOT-input
wire whose signed correlation on one fixed probe is at least 1/(3K),
where K = 2^t - 1. The inequality clears the uniform denominator. -/
theorem calibratedTriple_has_correlated_probeTap (positive : 0 < b) (D : Fin 3 → Circuit)
    (shape : 2*width b*7+p+1 = 6*(2^t-1))
    (fit : ∀ j, Admissible (2*width b*7+p) s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (errors : ∀ X, tripleErrorCount (target b p) D X ≤ 1)
    (perfect : ∀ j, (D j).eval (input (fun _ : Fin (2*width b*7+p) => false)) = true) :
    ∃ i : Fin 7, (i = 2 ∨ i = 4) ∧ ∃ k : TripleTranscriptTap D,
      (Fintype.card (LayeredWord b) : ℤ) ≤ ((6*(2^t-1) : ℕ) : ℤ) *
        (∑ x : LayeredWord b, thresholdLabelSign even x * ((tripleTapValue D k (probe p i x)).toNat : ℤ)) := by
  classical
  obtain ⟨i,choice,read⟩ := calibratedTriple_parity_threshold D shape fit limit errors perfect
  let h := railStateWeight (width b) i.val / 2 + 1
  let a (k : TripleTranscriptTap D) (x : LayeredWord b) := tripleTapValue D k (probe p i x)
  have threshold (x : LayeredWord b) : even x = true ↔ h ≤ ∑ k, tripleTapWeight D k * (a k x).toNat := by
    rw [read x, tripleTranscriptSum_eq_taps D fit (probe p i x)]
    simp only [h, a, decide_eq_true_eq]
  obtain ⟨k,_,corr⟩ :=
    exists_weightedThresholdTap_correlation even (tripleTapWeight D) a h (even_balanced positive) threshold
  refine ⟨i,choice,k,?_⟩
  let dot : ℤ := ∑ x : LayeredWord b, thresholdLabelSign even x * ((a k x).toNat : ℤ)
  change (Fintype.card (LayeredWord b) : ℤ) ≤ ((6*(2^t-1) : ℕ) : ℤ) * dot
  change (Fintype.card (LayeredWord b) : ℤ) ≤ 2 * ((∑ j, tripleTapWeight D j : ℕ) : ℤ) * dot at corr
  have positiveDot : 0 ≤ dot := by
    by_contra! neg
    have nonpos := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * ((∑ j, tripleTapWeight D j : ℕ) : ℤ) by positivity) neg.le
    have nonempty : 0 < Fintype.card (LayeredWord b) := Fintype.card_pos
    omega
  have mass : ((∑ j, tripleTapWeight D j : ℕ) : ℤ) ≤ ((3*(2^t-1) : ℕ) : ℤ) := by
    exact_mod_cast tripleTapWeight_sum_le D limit
  have doubled : 2 * ((∑ j, tripleTapWeight D j : ℕ) : ℤ) ≤ ((6*(2^t-1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at *
    omega
  exact corr.trans (mul_le_mul_of_nonneg_right doubled positiveDot)

end PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph
