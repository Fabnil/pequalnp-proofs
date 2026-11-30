import NearBalancedMatchingProbe
import MatchingCubicRadius
import MinPlusMonotoneThreshold

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (enabled)
open ConnectedGap (BoardConnected)
open MatchingStarCNF (MatchingDecision MatchingMissingEdgesAtLeast)
open MinPlus (zeroCosts)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- An approximate minimum on the upper cost band, required only when the
minimum cover cost is at least one. -/
def PositiveUpperBandRelativeCost (B : Finset Triple) (width : ℕ) (F : (↥B → ℝ) → ℝ)
    (factor : ℝ) : Prop :=
  ∀ allow, UpperBinaryCostBand B width allow →
    (∀ flags, Satisfies flags (perfectCNF B) → 1 ≤ weightedScore (zeroCosts allow) (point flags)) →
    (∀ flags, Satisfies flags (perfectCNF B) → F (zeroCosts allow) ≤
      factor * weightedScore (zeroCosts allow) (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore (zeroCosts allow) (point flags) ≤ F (zeroCosts allow)

/-- Monotone separation of perfect matching from needing at least `d`
forbidden edges in any perfect matching of the complete graph. -/
def MatchingGapMonotone (m d budget : ℕ) : Prop :=
  ∃ D : Circuit, Admissible (Fintype.card (Edge (m+1))) budget D ∧ Monotone2 D ∧
    (∀ X, MatchingDecision m X → D.eval (input X) = true) ∧
    (∀ X, MatchingMissingEdgesAtLeast m d X → D.eval (input X) = false)

/-- A single board with literal probes transfers the matching promise lower bound. -/
theorem min_plus_matching_gap_lower_of_probe {m d L s : ℕ} {B : Finset Triple}
    (wires : ↥B → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (band : ∀ X, UpperBinaryCostBand B (Fintype.card (Edge (m+1))+1) (enabled wires X))
    (minPos : ∀ X flags, Satisfies flags (perfectCNF B) →
      1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags))
    (yes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF B) ∧
      weightedScore (zeroCosts (enabled wires X)) (point flags) = 1)
    (no : ∀ e X, MatchingMissingEdgesAtLeast m e X → ∀ flags, Satisfies flags (perfectCNF B) →
      (e : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags))
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a) (C : MinPlus.Circuit ↥B s) {factor : ℝ}
    (factorLe : factor ≤ (d : ℝ))
    (correct : PositiveUpperBandRelativeCost B (Fintype.card (Edge (m+1))+1)
      (fun x => C.eval x C.output) factor) : L ≤ 2*s*(d+1)^2 := by
  apply hard
  apply MinPlus.monotone_separates_threshold C wires d (MatchingDecision m) (MatchingMissingEdgesAtLeast m d)
  · intro X accepted
    obtain ⟨witness, fit, value⟩ := yes X accepted
    have high := (correct _ (band X) (minPos X)).1 witness fit
    rw [value, mul_one] at high
    exact high.trans factorLe
  · intro X rejected
    obtain ⟨flags, fit, low⟩ := (correct _ (band X) (minPos X)).2
    have large := no d X rejected flags fit
    exact (lt_add_of_pos_right (d : ℝ) zero_lt_one).trans_le (large.trans low)

/-- A perfect-matching promise lower bound transfers to positive-optimum
min-plus approximation on the upper cost band. -/
theorem exists_near_balanced_positive_min_plus_lower (m r d L : ℕ) (evenVertices : Even (m+1))
    (rLarge : 24 ≤ r) (sourceFits : 3234*(m+1)^2 ≤ 3^r)
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a) :
    ∃ B : Finset Triple,
      12^r ≤ B.card ∧ B.card ≤ 250*12^r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      Even B.card ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : MinPlus.Circuit ↥B s) (factor : ℝ), factor ≤ (d : ℝ) →
        PositiveUpperBandRelativeCost B (Fintype.card (Edge (m+1))+1)
          (fun x => C.eval x C.output) factor → L ≤ 2*s*(d+1)^2 := by
  obtain ⟨B, wires, lo, hi, connected, girth, even, degree, possible, band, minPos, yes, no⟩ :=
    exists_near_balanced_matching_gap_probe m r evenVertices rLarge sourceFits
  refine ⟨B, lo, hi, connected, girth, even, degree, possible, ?_⟩
  intro s C factor factorLe correct
  exact min_plus_matching_gap_lower_of_probe wires band minPos yes no hard C factorLe correct

theorem upperBinaryCostBand_mono {B : Finset Triple} {w z : ℕ} (le : w ≤ z)
    {allow : ↥B → Bool} (inside : UpperBinaryCostBand B w allow) : UpperBinaryCostBand B z allow :=
  ⟨inside.1, inside.2.trans (by exact_mod_cast Nat.add_le_add_left le (B.card/2))⟩

theorem edge_count_le_square (n : ℕ) : Fintype.card (Edge n) ≤ n^2 := by
  have le := Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using le

/-- The window has order `(log T)^6` and the factor has order `(log T)^3`.
The external Boolean lower bound is used as an explicit hypothesis. -/
theorem exists_polylog_band_positive_min_plus_lower (r L : ℕ) (large : 100 ≤ r)
    (hard : ∀ a, MatchingGapMonotone (2*r^3-1) (r^3/2) a → L ≤ a) :
    ∃ B : Finset Triple,
      12^r ≤ B.card ∧ B.card ≤ 250*12^r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      Even B.card ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : MinPlus.Circuit ↥B s) (factor : ℝ), factor ≤ ((r^3/2 : ℕ) : ℝ) →
        PositiveUpperBandRelativeCost B (4*r^6+1) (fun x => C.eval x C.output) factor →
        L ≤ 2*s*(r^3/2+1)^2 := by
  have powerPos : 0 < r^3 := pow_pos (by omega) _
  have vertices : 2*r^3-1+1 = 2*r^3 := by omega
  have even : Even (2*r^3-1+1) := by rw [vertices]; exact ⟨r^3, by ring⟩
  have fits : 3234*(2*r^3-1+1)^2 ≤ 3^r := by rw [vertices]; exact matching_cubic_source_fits r large
  have wide : Fintype.card (Edge (2*r^3-1+1))+1 ≤ 4*r^6+1 := calc
    _ ≤ (2*r^3)^2+1 := by rw [vertices]; exact Nat.succ_le_succ (edge_count_le_square _)
    _ = _ := by ring
  obtain ⟨B, lo, hi, connected, girth, evenB, degree, possible, lift⟩ :=
    exists_near_balanced_positive_min_plus_lower (2*r^3-1) r (r^3/2) L even (by omega) fits hard
  exact ⟨B, lo, hi, connected, girth, evenB, degree, possible, fun s C factor le correct =>
    lift s C factor le (fun allow inside positive => correct allow (upperBinaryCostBand_mono wide inside) positive)⟩

end PEqualNP.ResolutionCover.RationalSimulation
