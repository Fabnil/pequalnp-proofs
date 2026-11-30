import NearBalancedMinPlusLowerBound
import IntegralMatchingCoverWeights
import MatchingSwitchObjective

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BinaryWeights (enabled)
open ConnectedGap
open MatchingStarCNF (formula exists_matching_occurrence_gap_wires matchingOccurrenceAffine
  matchingOccurrenceAffine_image matchingOccurrenceAffine_lifts matching_trimmed_affine_integral
  matching_occurrence_raw_count_le MatchingDecision MatchingMissingEdgesAtLeast)
open MinPlus (zeroCosts)
open PerfectCover (Triple occurrenceBoard perfectCNF boardEmbedding)
open Polytope (point weightedScore)

/-- The matching probes and their fixed, globally unused reserve are retained
alongside the weighted objective of the very same board. -/
structure MatchingBoardUnusedProbes (m r : ℕ) where
  board : Finset Triple
  unusedRows : Finset ↥board
  wires : ↥board → Bool ⊕ Fin (Fintype.card (Edge (m+1)))
  rowLower : 12^r ≤ board.card
  rowUpper : board.card ≤ 720*12^r
  unusedLower : 12^r ≤ unusedRows.card
  widthRoom : 2*(Fintype.card (Edge (m+1))+1) ≤ 12^r
  connected : BoardConnected board
  girth : NoShort (board.card.log2/2) board
  even : Even board.card
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  possible : Satisfiable (perfectCNF board)
  objective : MatchingSwitchObjective board m
  charged : ∀ X t, t ∈ unusedRows → enabled wires X t = false
  unused : ∀ flags, Satisfies flags (perfectCNF board) → ∀ t ∈ unusedRows, flags t = false
  band : ∀ X, UpperBinaryCostBand board (Fintype.card (Edge (m+1))+1) (enabled wires X)
  positive : ∀ X flags, Satisfies flags (perfectCNF board) →
    1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags)
  yes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF board) ∧
    weightedScore (zeroCosts (enabled wires X)) (point flags) = 1
  no : ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF board) →
    (d : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags)

theorem exists_matching_board_unused_probes (m r : ℕ) (even : Even (m+1)) (large : 24 ≤ r)
    (fits : 3234*(m+1)^2 ≤ 3^r) : Nonempty (MatchingBoardUnusedProbes m r) := by
  classical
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
  let U : Finset ↥R.board := (Finset.univ : Finset ↥(R.board \ R.core)).map
    (boardEmbedding (Finset.sdiff_subset : R.board \ R.core ⊆ R.board))
  have uSize : U.card = B.card+1 := by
    dsimp only [U]
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset R.extension.included, R.card_board, R.card_core]
    omega
  have avoids (flags) (fit : Satisfies flags (perfectCNF R.board)) (t) (mem : t ∈ U) : flags t = false := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp mem
    exact (((R.extension.covers_iff flags).mp fit).2 _ (Finset.mem_sdiff.mp u.property).2).trans (R.off _)
  obtain ⟨D, ⟨pad, C, V, vSize, vInside, vUnused⟩, dPos, dSize, dEven, connected, dLong, dDeg⟩ :=
    connect_with_unused_padding_preserving_spares B R.board (s := 3*R.copies*R.s)
      (by rw [R.card_board]; ring) (R.shores 0) pFit bSpare R.spare bGirth R.girth bDeg R.degree U avoids
  have subsetSize := Finset.card_le_card pad.included
  have paddingSize := R.card_board_le
  have twelvePos : 0 < (12 : ℕ)^r := by positivity
  have upper : D.card ≤ 720*12^r := by omega
  have expCap : 720*12^r ≤ 16^r := calc
    _ = (720*12^24)*12^(r-24) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le large]
    _ ≤ 16^24*16^(r-24) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le large]
  have girth : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt dPos) (by decide : 0 < 2) (by
      have power := upper.trans expCap
      convert power using 1
      rw [show 2*(2*r) = 4*r by omega, pow_mul]
      norm_num) dLong
  have widthRoom : 2*(Fintype.card (Edge (m+1))+1) ≤ 12^r := by
    have edges := edge_count_le_square (m+1)
    have sqPos : 0 < (m+1)^2 := by positivity
    have across : (3:ℕ)^r ≤ 12^r := Nat.pow_le_pow_left (by decide) _
    omega
  obtain ⟨wire, onSpare, possible, band, positive, yes, no⟩ :=
    extend_anchored_matching_gap_probe_with_spares σ τ E pad aSat aMass aYes aNo bMass bScore
  obtain ⟨bias, coef, biasBound, rawBound, entries⟩ := matching_trimmed_affine_integral m hs K
  have coefBound (t : ↥A) (e : Edge (m+1)) : (coef t e).natAbs ≤ 66*(m+1)^2+1 :=
    (rawBound t e).trans (Nat.succ_le_succ (matching_occurrence_raw_count_le m))
  obtain ⟨objective⟩ := connected_matching_switch_objective R E C (matchingOccurrenceAffine m hs K)
    (matchingOccurrenceAffine_image m even hs K) (matchingOccurrenceAffine_lifts m hs K)
    bias coef biasBound coefBound entries
  refine ⟨⟨D, V, wire, by omega, upper, by omega, widthRoom, connected, girth, dEven, dDeg,
    possible, objective, ?_, vUnused, band, positive, yes, no⟩⟩
  intro X t mem
  simp [enabled, onSpare t (vInside t mem)]

end PEqualNP.ResolutionCover.RationalSimulation
