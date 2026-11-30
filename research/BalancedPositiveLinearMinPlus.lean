import BalancedCliqueLinearProbe
import BalancedPositiveRelativeMinPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open BinaryWeights (cliqueDecision)
open Polynomial

theorem clique_fixed_size_of_balanced_positive_linear_optimizers {p : Polynomial ℕ}
    (opt : PositiveBalancedMinPlusOptimizers (fun T factor => factor ≤ max 1 ((T : ℝ)/32768)) p) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  refine ⟨encodingGates+3*linearGapRows + optimizerGatePolynomial (12*p+12*X+40) linearGapRows, ?_⟩
  intro n k
  obtain ⟨D, prepare, threshold, rows, thresholdCap, factorCap, connected, girth, even, degree,
    possible, prep, legal, minPos, yes, no⟩ := exists_balanced_clique_linear_probe n k
  obtain ⟨s, C, factor, gates, _, factorBound, correct⟩ := opt D connected girth even degree possible
  obtain ⟨f, compiled, decides⟩ := cb_threshold_for_min_plus C p linearGapRows
    (by simpa only [Fintype.card_coe] using rows) (by simpa only [Fintype.card_coe] using gates)
    threshold (by simpa only [Fintype.card_coe] using thresholdCap)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  have enlarged : encodingGates.eval n+3*D.card ≤ encodingGates.eval n+3*linearGapRows.eval n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 3 rows) _
  refine Cb.congr (Cb.comp (prep.mono enlarged) compiled) ?_
  intro input
  rw [Bool.eq_iff_iff, decides]
  obtain ⟨upper, flags, valid, lower⟩ := correct _ (legal input) (minPos input)
  constructor
  · intro small
    cases rejected : cliqueDecision k input with
    | false => exact (not_lt_of_ge (lower.trans small) (no input rejected flags valid)).elim
    | true => rfl
  · intro accepted
    obtain ⟨witness, fit, cost⟩ := yes input accepted
    have bound := upper witness fit
    rw [cost, mul_one] at bound
    exact bound.trans (factorBound.trans factorCap)

/-- On connected degree-three, logarithmic-girth boards, approximating the
balanced binary cost optimum within the stated linear factor, even only on
inputs of positive optimum, has the same nonuniform consequence as exact optimization. -/
theorem np_subset_pPoly_iff_balanced_positive_min_plus_linear :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ,
      PositiveBalancedMinPlusOptimizers (fun T factor => factor ≤ max 1 ((T : ℝ)/32768)) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, gates, correct⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, 1, gates, le_rfl, le_max_left _ _, correct.positiveRelative le_rfl⟩
  · rintro ⟨p, opt⟩
    obtain ⟨b, slices⟩ := clique_fixed_size_of_balanced_positive_linear_optimizers opt
    apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
    exact ksat3_in_PPoly_of_clique_slices slices rawEdgeSlice polynomial_rawEdgeSlice
      (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem p_ne_np_of_no_balanced_positive_min_plus_linear
    (absence : ∀ p : Polynomial ℕ,
      ¬ PositiveBalancedMinPlusOptimizers (fun T factor => factor ≤ max 1 ((T : ℝ)/32768)) p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p, opt⟩ := np_subset_pPoly_iff_balanced_positive_min_plus_linear.mp small
  exact absence p opt

end PEqualNP.ResolutionCover.RationalSimulation
