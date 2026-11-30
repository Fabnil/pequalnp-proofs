import BalancedUnusedCostRepair
import NearBalancedMinPlusLowerBound
import MinPlusInputLoad
import BalancedMinPlusApproximation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.ProofComplexity (Satisfies)
open BinaryWeights (enabled)
open MatchingStarCNF (MatchingDecision MatchingMissingEdgesAtLeast)
open MinPlus (zeroCosts)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

theorem ExactBalancedCost.positive_on_zero_band {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exact : ExactBalancedCost B F) : PositiveUpperBandRelativeCost B 0 F 1 := by
  intro allow inside _
  have legal : BalancedBinaryCost B (zeroCosts allow) := by
    refine ⟨fun t => ?_, le_antisymm (by simpa only [Nat.add_zero] using inside.2) inside.1⟩
    cases h : allow t <;> simp [zeroCosts, h]
  exact (exact.relative le_rfl) _ legal

/-- From a circuit below the matching threshold bound, find one positive
probe of optimum one whose value overshoots on the raw costs. Every repair
using the same number of unused rows restores the balanced guarantee. -/
theorem balanced_min_plus_overestimate_on_unused_rows {B : Finset Triple} {m d L s width : ℕ}
    (wires : ↥B → Bool ⊕ Fin (Fintype.card (Edge (m+1)))) (U : Finset ↥B)
    (band : ∀ X, UpperBinaryCostBand B width (enabled wires X)) (room : width ≤ U.card)
    (charged : ∀ X t, t ∈ U → enabled wires X t = false)
    (unused : ∀ flags, Satisfies flags (perfectCNF B) → ∀ t ∈ U, flags t = false)
    (positive : ∀ X flags, Satisfies flags (perfectCNF B) →
      1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags))
    (yes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF B) ∧
      weightedScore (zeroCosts (enabled wires X)) (point flags) = 1)
    (no : ∀ X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF B) →
      (d : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags))
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a) (C : MinPlus.Circuit ↥B s) {factor : ℝ}
    (correct : PositiveUpperBandRelativeCost B 0 (fun x => C.eval x C.output) factor)
    (small : 2*s*(d+1)^2 < L) :
    ∃ (X : Fin (Fintype.card (Edge (m+1))) → Bool) (e : ℕ), MatchingDecision m X ∧ e ≤ width ∧
      (d : ℝ) < C.eval (zeroCosts (enabled wires X)) C.output ∧
      (∑ t, zeroCosts (enabled wires X) t) = ((B.card/2+e : ℕ) : ℝ) ∧
      (∃ S : Finset ↥B, S ⊆ U ∧ S.card = e) ∧
      ∀ S : Finset ↥B, S ⊆ U → S.card = e →
        BalancedBinaryCost B (zeroCosts (allowOnRows S (enabled wires X))) ∧
        (∀ flags, Satisfies flags (perfectCNF B) →
          weightedScore (zeroCosts (allowOnRows S (enabled wires X))) (point flags) =
            weightedScore (zeroCosts (enabled wires X)) (point flags)) ∧
        1 ≤ C.eval (zeroCosts (allowOnRows S (enabled wires X))) C.output ∧
        C.eval (zeroCosts (allowOnRows S (enabled wires X))) C.output ≤ factor ∧
        (d : ℝ)-factor < (C.inputLoad (fun t => decide (t ∈ S)) C.output : ℝ) := by
  classical
  have atZero {allow : ↥B → Bool} (legal : BalancedBinaryCost B (zeroCosts allow)) :
      UpperBinaryCostBand B 0 allow :=
    ⟨legal.2.ge, by simpa only [Nat.add_zero] using legal.2.le⟩
  have repairs (X) := exists_balanced_unused_cost_repair (enabled wires X) (band X) U (charged X) room
  have above (X) (rejected : MatchingMissingEdgesAtLeast m d X) :
      (d : ℝ) < C.eval (zeroCosts (enabled wires X)) C.output := by
    obtain ⟨e, _, _, ⟨S,sub,size⟩, all⟩ := repairs X
    obtain ⟨legal, same⟩ := all S sub size
    have scoreEq (flags) (fit : Satisfies flags (perfectCNF B)) :=
      same flags (fun t h => unused flags fit t (sub h))
    have repairedPositive (flags) (fit : Satisfies flags (perfectCNF B)) :
        1 ≤ weightedScore (zeroCosts (allowOnRows S (enabled wires X))) (point flags) := by
      rw [scoreEq flags fit]
      exact positive X flags fit
    obtain ⟨flags, valid, lower⟩ := (correct _ (atZero legal) repairedPositive).2
    rw [scoreEq flags valid] at lower
    have monotone := C.eval_mono (x := zeroCosts (allowOnRows S (enabled wires X)))
      (y := zeroCosts (enabled wires X)) (fun t => by
        by_cases hit : t ∈ S
        · simp [allowOnRows, hit, zeroCosts, charged X t (sub hit)]
        · simp [zeroCosts, allowOnRows, hit]) C.output
    exact (lt_add_of_pos_right (d:ℝ) zero_lt_one).trans_le ((no X rejected flags valid).trans (lower.trans monotone))
  obtain ⟨X, accepted, overshot⟩ : ∃ X, MatchingDecision m X ∧
        (d : ℝ) < C.eval (zeroCosts (enabled wires X)) C.output := by
    by_contra h
    apply (not_le_of_gt small)
    apply hard
    exact MinPlus.monotone_separates_threshold C wires d (MatchingDecision m) (MatchingMissingEdgesAtLeast m d)
      (fun X yes => le_of_not_gt (fun hit => h ⟨X,yes,hit⟩)) above
  obtain ⟨e, cap, total, existsFix, all⟩ := repairs X
  refine ⟨X,e,accepted,cap,overshot,total,existsFix,?_⟩
  intro S sub size
  obtain ⟨legal, same⟩ := all S sub size
  have scoreEq (flags) (fit : Satisfies flags (perfectCNF B)) :=
    same flags (fun t h => unused flags fit t (sub h))
  have repairedPositive (flags) (fit : Satisfies flags (perfectCNF B)) :
      1 ≤ weightedScore (zeroCosts (allowOnRows S (enabled wires X))) (point flags) := by
    rw [scoreEq flags fit]
    exact positive X flags fit
  obtain ⟨upper, flags, fit, lower⟩ := correct _ (atZero legal) repairedPositive
  obtain ⟨best, bestFit, cost⟩ := yes X accepted
  have sharpUpper := upper best bestFit
  rw [scoreEq best bestFit, cost, mul_one] at sharpUpper
  have diff := C.eval_le_eval_add_inputLoad (fun t => decide (t ∈ S))
    (x := zeroCosts (enabled wires X)) (y := zeroCosts (allowOnRows S (enabled wires X)))
    (fun t => by
      by_cases hit : t ∈ S
      · simp [zeroCosts, allowOnRows, hit, charged X t (sub hit)]
      · simp [zeroCosts, allowOnRows, hit]) C.output
  exact ⟨legal, scoreEq, (repairedPositive flags fit).trans lower, sharpUpper,
    by linarith only [overshot, diff, sharpUpper]⟩

/-- If a nonzero load is required on every `e`-subset of `U`, fewer than
`e` of its rows can be missing from the circuit's input gates. -/
theorem card_inputRows_inter_of_subset_load {V : Type} [DecidableEq V] {s e : ℕ}
    (C : MinPlus.Circuit V s) (U : Finset V)
    (loads : ∀ S : Finset V, S ⊆ U → S.card = e → 0 < C.inputLoad (fun t => decide (t ∈ S)) C.output) :
    U.card+1 ≤ (U ∩ C.inputRows).card+e := by
  by_contra! lack
  have split := Finset.card_sdiff_add_card_inter U C.inputRows
  obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq (show e ≤ (U \ C.inputRows).card by omega)
  have disjoint : Disjoint S C.inputRows := by
    exact Finset.disjoint_left.mpr (fun t hit used => (Finset.mem_sdiff.mp (sub hit)).2 used)
  have reading := loads S (fun t hit => (Finset.mem_sdiff.mp (sub hit)).1) size
  rw [C.inputLoad_eq_zero_of_disjoint S disjoint] at reading
  omega

end PEqualNP.ResolutionCover.RationalSimulation
