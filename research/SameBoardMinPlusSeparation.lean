import NearBalancedMinPlusLowerBound
import IntegralMatchingCoverWeights
import MatchingSwitchObjective

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap
open MatchingStarCNF (formula PerfectFlag exists_matching_occurrence_gap_wires matchingOccurrenceAffine
  matchingOccurrenceAffine_image matchingOccurrenceAffine_lifts matching_trimmed_affine_integral
  matching_occurrence_raw_count_le)
open PerfectCover (Triple occurrenceBoard perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

/-- The upper compiler's Boolean threshold is a comparison with the explicit
minimum obtained from one integer-weight perfect matching. -/
theorem MatchingSwitchObjective.threshold_of_perfect_matching {D : Finset Triple} {m : ℕ}
    (O : MatchingSwitchObjective D m) (X : Fin (Fintype.card ↥D) → Bool) (k : ℕ) :
    let w (t : ↥D) := -(if X (Fintype.equivFin ↥D t) then (2:ℝ) else 1)
    ∀ (x : Edge (m+1) → Bool), PerfectFlag x →
      (∀ y, PerfectFlag y → weightedScore (integralMatchingWeights O.read O.coef w) (point x) ≤
        weightedScore (integralMatchingWeights O.read O.coef w) (point y)) →
      (boardThresholdBit D k X = true ↔
        (∑ t : ↥O.core, w (O.read t) * (O.bias t : ℝ)) +
        weightedScore (integralMatchingWeights O.read O.coef w) (point x) +
        (∑ t ∈ O.anchors, w t) + (∑ t ∈ O.bridges, w t) + switchModeCost O.modeRow w ≤ -((k+1 : ℕ) : ℝ)) := by
  classical
  intro w x perfect optimal
  obtain ⟨flags, minCover, score⟩ := O.realizes w x perfect optimal
  have negative (b : ↥D → Bool) : weightedScore w (point b) =
      -(ThresholdCNF.boardScore D (fun t => X (Fintype.equivFin ↥D t)) b : ℝ) := by
    rw [ThresholdCNF.boardScore_cast]
    simp only [w, weightedScore, neg_mul, Finset.sum_neg_distrib]
  rw [← score, boardThresholdBit, decide_eq_true_eq]
  constructor
  · rintro ⟨b, fit, enough⟩
    have cmp := minCover.2 b fit
    rw [negative b] at cmp
    have realEnough : ((k+1 : ℕ) : ℝ) ≤
        (ThresholdCNF.boardScore D (fun t => X (Fintype.equivFin ↥D t)) b : ℝ) := by exact_mod_cast enough
    exact cmp.trans (neg_le_neg realEnough)
  · intro low
    rw [negative] at low
    exact ⟨flags, minCover.1, by exact_mod_cast neg_le_neg_iff.mp low⟩

/-- The exact balanced optimizer and the lower bound for a wider band apply
to the same fixed board. Its arbitrary weighted objective reduces to one
ordinary weighted perfect matching and independent binary choices. -/
theorem exists_same_board_min_plus_separation (r L : ℕ) (large : 100 ≤ r)
    (hard : ∀ a, MatchingGapMonotone (2*r^3-1) (r^3/2) a → L ≤ a) :
    ∃ D : Finset Triple,
      12^r ≤ D.card ∧ D.card ≤ 720*12^r ∧ BoardConnected D ∧ NoShort (D.card.log2/2) D ∧
      Even D.card ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      Nonempty (MatchingSwitchObjective D (2*r^3-1)) ∧
      (∀ h : ℕ, (∀ k : Fin (2*(D.image (fun t => t 0)).card),
          HasCircuitSize (Fintype.card ↥D) (boardThresholdBit D k.val) h) →
        ∃ (s : ℕ) (C : MinPlus.Circuit ↥D s),
          s ≤ 20*D.card*(ExplicitReal.TopCappedRails.budget D.card+8*h+3)+25*D.card+67 ∧
          ExactBalancedCost D (fun x => C.eval x C.output)) ∧
      ∀ s (C : MinPlus.Circuit ↥D s) (factor : ℝ), factor ≤ ((r^3/2 : ℕ) : ℝ) →
        PositiveUpperBandRelativeCost D (4*r^6+1) (fun x => C.eval x C.output) factor →
        L ≤ 2*s*(r^3/2+1)^2 := by
  let m := 2*r^3-1
  have powPos : 0 < r^3 := pow_pos (by omega) _
  have vertices : m+1 = 2*r^3 := by dsimp [m]; omega
  have even : Even (m+1) := by rw [vertices]; exact ⟨r^3, by ring⟩
  have fits : 3234*(m+1)^2 ≤ 3^r := by rw [vertices]; exact matching_cubic_source_fits r large
  have wide : Fintype.card (Edge (m+1))+1 ≤ 4*r^6+1 := calc
    _ ≤ (2*r^3)^2+1 := by rw [vertices]; exact Nat.succ_le_succ (edge_count_le_square _)
    _ = _ := by ring
  obtain ⟨rows, hs, K, σ, _, aSize, aGirth, aSpare, aDeg, aSat, aMass, aYes, aNo⟩ :=
    exists_matching_occurrence_gap_wires m even (2*r) (by omega)
  let A := occurrenceBoard hs K (formula m)
  have aCap : A.card ≤ 12^r := calc
    _ ≤ 3234*4^r*(m+1)^2 := by
      simpa only [pow_mul (2 : ℕ) 2 r, show (2 : ℕ)^2 = 4 by decide] using aSize
    _ = (3234*(m+1)^2)*4^r := by ring
    _ ≤ 3^r*4^r := Nat.mul_le_mul_right _ fits
    _ = _ := by rw [← mul_pow]; norm_num
  obtain ⟨B, τ, E, bSize, bGirth, bSpare, bDeg, bMass, bScore⟩ :=
    exists_anchored_cost_wires (12^r) σ aGirth aSpare aDeg
  change B.card = A.card+12^r+1 at bSize
  obtain ⟨R⟩ := exists_protected_switch_reservoir (B.card+1) r (by omega)
  obtain ⟨padding, optimal, _⟩ := minimum_cover_of_modes R.row R.cover_modes (fun _ => 0)
  have pFit := R.extension.extend_satisfies optimal.1
  obtain ⟨D, ⟨pad, C⟩, dPos, dSize, dEven, connected, dLong, dDeg⟩ :=
    connect_with_unused_padding_and_fixed_covers B R.board (s := 3*R.copies*R.s)
      (by rw [R.card_board]; ring) (R.shores 0) pFit bSpare R.spare bGirth R.girth bDeg R.degree
  have subsetSize := Finset.card_le_card pad.included
  have paddingSize := R.card_board_le
  have twelvePos : 0 < (12 : ℕ)^r := by positivity
  have upper : D.card ≤ 720*12^r := by omega
  have rLarge : 24 ≤ r := by omega
  have expCap : 720*12^r ≤ 16^r := calc
    _ = (720*12^24)*12^(r-24) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le rLarge]
    _ ≤ 16^24*16^(r-24) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le rLarge]
  have girth : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt dPos) (by decide : 0 < 2) (by
      have power := upper.trans expCap
      convert power using 1
      rw [show 2*(2*r) = 4*r by omega, pow_mul]
      norm_num) dLong
  obtain ⟨wire, possible, band, positive, yes, no⟩ :=
    extend_anchored_matching_gap_probe σ τ E pad aSat aMass aYes aNo bMass bScore
  obtain ⟨bias, coef, biasBound, rawBound, entries⟩ := matching_trimmed_affine_integral m hs K
  have coefBound (t : ↥A) (e : Edge (m+1)) : (coef t e).natAbs ≤ 66*(m+1)^2+1 :=
    (rawBound t e).trans (Nat.succ_le_succ (matching_occurrence_raw_count_le m))
  have objective := connected_matching_switch_objective R E C (matchingOccurrenceAffine m hs K)
    (matchingOccurrenceAffine_image m even hs K) (matchingOccurrenceAffine_lifts m hs K)
    bias coef biasBound coefBound entries
  refine ⟨D, by omega, upper, connected, girth, dEven, dDeg, possible, objective, ?_, ?_⟩
  · intro h small
    obtain ⟨s,T,cap,_,correct⟩ := exists_min_plus_of_boolean_thresholds D dEven possible h small
    exact ⟨s,T,cap,correct⟩
  · intro s T factor factorLe correct
    exact min_plus_matching_gap_lower_of_probe wire band positive yes no hard T factorLe
      (fun allow inside minPos => correct allow (upperBinaryCostBand_mono wide inside) minPos)

end PEqualNP.ResolutionCover.RationalSimulation
