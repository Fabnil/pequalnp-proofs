import CodeBoardGap
import CliquePositiveCostCore
import LinearGapPaddingBudget
import BalancedLiteralPaddingScores
import BalancedLiteralPadding

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cmp)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (cliqueDecision)
open ConnectedGap (BoardConnected connect_with_unused_padding exists_dense_padding_supply
  exists_linear_gap_padding_radius exists_next_multiple exists_linear_gap_threshold)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

noncomputable def linearGapRows : Polynomial ℕ :=
  Polynomial.C (2^120) * (encodingRows + 1)^2

/-- A fixed, connected board encodes each fixed CLIQUE slice using balanced
binary costs. Every input has positive optimum, YES has optimum one, and
NO lies strictly above a threshold at least the stated fraction of the rows. -/
theorem exists_balanced_clique_linear_probe (n : ℕ) (k : Fin (n+1)) :
    ∃ (D : Finset Triple) (prepare : (Edge n → Bool) → ↥D → Bool) (threshold : ℕ),
      D.card ≤ linearGapRows.eval n ∧ threshold ≤ D.card ∧
      max (1 : ℝ) ((D.card : ℝ)/32768) ≤ (threshold : ℝ) ∧
      BoardConnected D ∧ NoShort (D.card.log2/2) D ∧ Even D.card ∧
      (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      Cmp (Edge n) ↥D (encodingGates.eval n + 3*D.card) prepare ∧
      (∀ X, BalancedBinaryCost D (MinPlus.zeroCosts (prepare X))) ∧
      (∀ X flags, Satisfies flags (perfectCNF D) →
        1 ≤ weightedScore (MinPlus.zeroCosts (prepare X)) (point flags)) ∧
      (∀ X, cliqueDecision k X = true → ∃ flags, Satisfies flags (perfectCNF D) ∧
        weightedScore (MinPlus.zeroCosts (prepare X)) (point flags) = 1) ∧
      ∀ X, cliqueDecision k X = false → ∀ flags, Satisfies flags (perfectCNF D) →
        (threshold : ℝ) < weightedScore (MinPlus.zeroCosts (prepare X)) (point flags) := by
  let U := encodingRows.eval n
  obtain ⟨r, rPos, radiusCap, quadratic⟩ := exists_linear_gap_padding_radius U
  obtain ⟨A, allow, aPos, small, longA, spareA, degreeA, possibleA, allowSize, yesA, noA⟩ :=
    exists_clique_charged_code_core n k (2*r) (by omega)
  have sourceCap : A.card ≤ 4^r*U := by
    simpa only [U, pow_mul (2 : ℕ) 2 r, show (2 : ℕ)^2 = 4 by decide] using small
  obtain ⟨m, mPos, enough, copiesCap⟩ := exists_next_multiple (12^r) A.card aPos
  let N := m*A.card
  have largePowers : (4 : ℕ)^r ≤ 12^r := Nat.pow_le_pow_left (by decide) _
  have twoRows : 2 ≤ N := by
    have h : 0 < (12 : ℕ)^r := by positivity
    omega
  obtain ⟨B, base, sourceSize, longB, spareB, degreeB, possibleB, baseSize, basePositive,
    baseYes, baseNo⟩ := exists_replicated_unit_cost_core mPos spareA longA degreeA possibleA
      allow allowSize (cliqueDecision k) yesA noA
  have bSize : B.card = N+1 := sourceSize
  obtain ⟨s, P, padding, paddingSize, supplyCap, shores, coverP, spareP, longP, degreeP⟩ :=
    exists_dense_padding_supply (B.card+1) r rPos
  obtain ⟨D, ⟨pad⟩, positiveD, sizeD, even, connected, longD, degreeD⟩ :=
    connect_with_unused_padding B P (by omega) (shores 0) coverP spareB spareP longB longP degreeB degreeP
  have includes : B.card ≤ D.card := Finset.card_le_card pad.included
  have linearSize : D.card ≤ 42*N+82+84*12^r := by omega
  have ratioSize : D.card ≤ 168*N := by omega
  obtain ⟨threshold, thresholdCap, factorCap, strictThreshold⟩ :=
    exists_linear_gap_threshold N D.card twoRows ratioSize (by omega)
  have power : D.card ≤ 16^r := calc
    _ ≤ 42*N+82+84*12^r := linearSize
    _ ≤ 42*(12^r+4^r*U)+82+84*12^r := by
      gcongr
      exact copiesCap.trans (Nat.add_le_add_left sourceCap _)
    _ = (42*U)*4^r+82+126*12^r := by ring
    _ ≤ (42*U+88)*4^r+126*12^r := by
      have powPos : 1 ≤ (4 : ℕ)^r := Nat.succ_le_of_lt (by positivity)
      rw [Nat.add_mul]
      omega
    _ ≤ _ := radiusCap
  have rows : D.card ≤ linearGapRows.eval n := by
    simpa [linearGapRows, U] using power.trans quadratic
  have girth : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt positiveD) (by decide : 0<2) (by
      convert power using 1
      rw [show 2*(2*r)=4*r by omega, pow_mul]
      norm_num) longD
  obtain ⟨F, compiled, reads, defaults, balanced⟩ :=
    exists_balanced_literal_padding pad.included pad.spare pad.outside pad.half pad.room
  let prepare (X : Edge n → Bool) := F (base X)
  have aLeN : A.card ≤ N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right A.card (Nat.succ_le_of_lt mPos)
  have prep : Cmp (Edge n) ↥D (encodingGates.eval n + 3*D.card) prepare :=
    (Cmp.comp baseSize compiled).mono (by omega)
  have possible : Satisfiable (perfectCNF D) := by
    obtain ⟨flags, valid⟩ := possibleB
    obtain ⟨lift, fit, _, _⟩ := pad.extendCover flags valid
    exact ⟨lift, fit⟩
  refine ⟨D, prepare, threshold, rows, thresholdCap, factorCap, connected, girth, even, degreeD,
    possible, prep, fun X => balanced (base X), ?_, ?_, ?_⟩
  · intro X flags valid
    exact (basePositive X _ (pad.restrictCover flags valid)).trans
      (padded_literal_cover_lower pad (base X) (prepare X) (reads (base X)) flags)
  · intro X yes
    obtain ⟨flags, valid, cost⟩ := baseYes X yes
    obtain ⟨lift, fit, same⟩ := exists_padded_literal_cover_same_cost pad (base X) (prepare X)
      (reads (base X)) (defaults (base X)) valid
    exact ⟨lift, fit, same.trans cost⟩
  · intro X no flags valid
    have lower := baseNo X no _ (pad.restrictCover flags valid)
    have charge : (N : ℝ)/168+1 ≤
        weightedScore (MinPlus.zeroCosts (base X)) (point (flags ∘ PerfectCover.boardEmbedding pad.included)) := by
      simpa only [N, Nat.cast_mul, mul_div_assoc] using lower
    exact (strictThreshold.trans_le charge).trans_le
      (padded_literal_cover_lower pad (base X) (prepare X) (reads (base X)) flags)

end PEqualNP.ResolutionCover.RationalSimulation
