import CliquePositiveCostCore
import QuadraticPaddingRadius
import BalancedLiteralPaddingScores
import BalancedLiteralPadding
import PolynomialCliqueTransfer

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cmp)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (cliqueDecision)
open ConnectedGap (BoardConnected connect_with_unused_padding exists_dense_padding_supply
  exists_quadratic_padding_radius)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial

noncomputable def positiveRowBase : Polynomial ℕ :=
  Polynomial.C (2^100) * (cliqueZeroRows + 2)^2

/-- Each fixed CLIQUE slice has balanced probes of minimum one on YES and
    minimum at least `m+1` on NO. The row bound is quadratic in `m`. -/
theorem exists_balanced_clique_positive_probe (n : ℕ) (k : Fin (n+1)) (m : ℕ) (mPos : 0 < m) :
    ∃ (D : Finset Triple) (prepare : (Edge n → Bool) → ↥D → Bool),
      m ≤ D.card ∧ D.card ≤ positiveRowBase.eval n * m^2 ∧
      BoardConnected D ∧ NoShort (D.card.log2 / 2) D ∧ Even D.card ∧
      (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      Cmp (Edge n) ↥D (2*D.card) prepare ∧
      (∀ X, BalancedBinaryCost D (MinPlus.zeroCosts (prepare X))) ∧
      (∀ X flags, Satisfies flags (perfectCNF D) →
        1 ≤ weightedScore (MinPlus.zeroCosts (prepare X)) (point flags)) ∧
      (∀ X, cliqueDecision k X = true → ∃ flags, Satisfies flags (perfectCNF D) ∧
        weightedScore (MinPlus.zeroCosts (prepare X)) (point flags) = 1) ∧
      ∀ X, cliqueDecision k X = false → ∀ flags, Satisfies flags (perfectCNF D) →
        (m:ℝ)+1 ≤ weightedScore (MinPlus.zeroCosts (prepare X)) (point flags) := by
  let a := cliqueZeroRows.eval n
  let U := m*a+1
  obtain ⟨r, positive, radiusCap, quadratic⟩ := exists_quadratic_padding_radius U
  obtain ⟨B, base, sourceLower, sourceSize, longB, spareB, degreeB, possibleB, baseSize,
    basePositive, baseYes, baseNo⟩ := exists_clique_positive_cost_core n k (2*r) (by omega) m mPos
  obtain ⟨s, P, padding, paddingSize, supplyCap, shores, coverP, spareP, longP, degreeP⟩ :=
    exists_dense_padding_supply (B.card+1) r positive
  obtain ⟨D, ⟨pad⟩, positiveD, sizeD, even, connected, longD, degreeD⟩ :=
    connect_with_unused_padding B P (by omega) (shores 0) coverP spareB spareP longB longP degreeB degreeP
  have baseCap : B.card ≤ 4^r*U := by
    have source : B.card ≤ 4^r*(m*a)+1 := by
      simpa only [a, pow_mul (2:ℕ) 2 r, show (2:ℕ)^2=4 by decide, Nat.mul_left_comm] using sourceSize
    have powPos : 0 < (4:ℕ)^r := by positivity
    dsimp only [U]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have power : D.card ≤ 16^r := calc
    _ ≤ 42*B.card+40+36*12^r+48*4^r := by omega
    _ ≤ 42*(4^r*U)+40+36*12^r+48*4^r := by gcongr
    _ ≤ 42*(4^r*U)+40*4^r+36*12^r+48*4^r := by
      have powPos : 0 < (4:ℕ)^r := by positivity
      omega
    _ = (42*U+88)*4^r+36*12^r := by ring
    _ ≤ _ := radiusCap
  have capU : U+1 ≤ m*(a+2) := by
    dsimp only [U]
    rw [Nat.mul_add]
    omega
  have rows : D.card ≤ positiveRowBase.eval n*m^2 := calc
    _ ≤ 2^100*(U+1)^2 := power.trans quadratic
    _ ≤ 2^100*(m*(a+2))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left capU _)
    _ = _ := by
      simp [positiveRowBase, Polynomial.eval_mul, Polynomial.eval_pow, a]
      ring
  have girth : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt positiveD) (by decide : 0<2) (by
      convert power using 1
      rw [show 2*(2*r)=4*r by omega, pow_mul]
      norm_num) longD
  obtain ⟨F, compiled, reads, defaults, balanced⟩ :=
    exists_balanced_literal_padding pad.included pad.spare pad.outside pad.half pad.room
  let prepare (X : Edge n → Bool) := F (base X)
  have includes := Finset.card_le_card pad.included
  have prep : Cmp (Edge n) ↥D (2*D.card) prepare :=
    (Cmp.comp baseSize compiled).mono (by omega)
  have possible : Satisfiable (perfectCNF D) := by
    obtain ⟨flags, valid⟩ := possibleB
    obtain ⟨lift, fit, _, _⟩ := pad.extendCover flags valid
    exact ⟨lift, fit⟩
  refine ⟨D, prepare, sourceLower.trans includes, rows, connected, girth, even, degreeD,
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
    exact (baseNo X no _ (pad.restrictCover flags valid)).trans
      (padded_literal_cover_lower pad (base X) (prepare X) (reads (base X)) flags)

end PEqualNP.ResolutionCover.RationalSimulation
