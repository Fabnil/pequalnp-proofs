import CliqueZeroCostProbe
import ConnectedUnusedPadding
import DensePaddingSupply
import BalancedLiteralPadding
import PolynomialCliqueTransfer

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (cliqueDecision)
open ConnectedGap (BoardConnected connect_with_unused_padding exists_dense_padding_supply)
open PerfectCover (Triple boardEmbedding perfectCNF)
open Polynomial

/-- Feasible covers using only the rows marked as allowed. -/
def CoverInAllowed (B : Finset Triple) (allowed : ↥B → Bool) : Prop :=
  ∃ flags, Satisfies flags (perfectCNF B) ∧ ∀ t, flags t = true → allowed t = true

noncomputable def balancedZeroRows : Polynomial ℕ :=
  Polynomial.C (2^96) * (cliqueZeroRows + 1)^12

private theorem exists_padding_radius (U : ℕ) : ∃ r : ℕ, 0 < r ∧
    (42*U+88)*4^r+36*12^r ≤ 16^r ∧ 16^r ≤ 2^96*(U+1)^12 := by
  let L := (U+1).log2
  let K := 8 + L
  let r := 3 * K
  have upper : U+1 < 2^(L+1) := Nat.lt_log2_self
  have lower : 2^L ≤ U+1 := Nat.log2_self_le (by omega)
  have factor : 2*(42*U+88) ≤ 4^r := calc
    _ ≤ 256 * (U+1) := by omega
    _ ≤ 256 * 2^(L+1) := Nat.mul_le_mul_left _ upper.le
    _ = 2^(L+9) := by
      rw [show (256 : ℕ) = 2^8 by decide, ← pow_add]
      congr 1
      omega
    _ ≤ 2^(2*r) := Nat.pow_le_pow_right (by decide) (by dsimp [r, K]; omega)
    _ = _ := by rw [pow_mul]; norm_num
  have first : 2*((42*U+88)*4^r) ≤ 16^r := calc
    _ = (2*(42*U+88))*4^r := by ring
    _ ≤ 4^r*4^r := Nat.mul_le_mul_right _ factor
    _ = _ := by rw [← mul_pow]; norm_num
  have large : 72 ≤ 2^K := (by decide : 72 ≤ 2^8).trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega))
  have second : 2*(36*12^r) ≤ 16^r := calc
    _ = 72 * 12^r := by ring
    _ ≤ 2^K * 12^r := Nat.mul_le_mul_right _ large
    _ = (2*12^3)^K := by rw [mul_pow, ← pow_mul]
    _ ≤ (16^3)^K := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]
  refine ⟨r, by dsimp [r, K]; omega, by omega, ?_⟩
  calc
    16^r = 2^96 * (2^L)^12 := by
      dsimp only [r, K]
      rw [show (16 : ℕ) = 2^4 by decide, ← pow_mul,
        show 4*(3*(8+L)) = 96+L*12 by omega, pow_add, pow_mul 2 L 12]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)

/-- One fixed admissible board suffices for each CLIQUE slice. The circuit
    preparing the allowed row mask uses at most twice the board size. -/
theorem exists_balanced_clique_zero_probe (n : ℕ) (k : Fin (n+1)) :
    ∃ (D : Finset Triple) (prepare : (Edge n → Bool) → ↥D → Bool),
      D.card ≤ balancedZeroRows.eval n ∧ BoardConnected D ∧ NoShort (D.card.log2 / 2) D ∧
      Even D.card ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      Cmp (Edge n) ↥D (2*D.card) prepare ∧
      (∀ X, BalancedBinaryCost D (MinPlus.zeroCosts (prepare X))) ∧
      ∀ X, cliqueDecision k X = true ↔ CoverInAllowed D (prepare X) := by
  let U := cliqueZeroRows.eval n
  obtain ⟨r, positive, radiusCap, polynomial⟩ := exists_padding_radius U
  obtain ⟨B, wires, _, originalSize, longB, spareB, degreeB, possibleB, decides⟩ :=
    exists_clique_zero_cost_probe n k (2*r) (by omega)
  obtain ⟨s, P, padding, paddingSize, supplyCap, shores, coverP, spareP, longP, degreeP⟩ :=
    exists_dense_padding_supply (B.card + 1) r positive
  have sizeP : P.card = 2*s + B.card + 1 := by omega
  obtain ⟨D, ⟨pad⟩, positiveD, sizeD, even, connected, longD, degreeD⟩ :=
    connect_with_unused_padding B P sizeP (shores 0) coverP spareB spareP longB longP degreeB degreeP
  have baseCap : B.card ≤ 4^r * U := by
    simpa only [U, pow_mul (2:ℕ) 2 r, show (2:ℕ)^2 = 4 by decide] using originalSize
  have power : D.card ≤ 16^r := calc
    _ ≤ 42*B.card + 40 + 36*12^r + 48*4^r := by omega
    _ ≤ 42*(4^r*U) + 40 + 36*12^r + 48*4^r := by gcongr
    _ ≤ 42*(4^r*U) + 40*4^r + 36*12^r + 48*4^r := by
      have positivePower : 0 < (4 : ℕ)^r := by positivity
      omega
    _ = (42*U+88)*4^r + 36*12^r := by ring
    _ ≤ _ := radiusCap
  have size : D.card ≤ balancedZeroRows.eval n := power.trans (by
    simpa [balancedZeroRows, Polynomial.eval_mul, Polynomial.eval_pow, U] using polynomial)
  have logarithmic : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt positiveD) (by decide : 0<2) (by
      convert power using 1
      rw [show 2*(2*r) = 4*r by omega, pow_mul]
      norm_num) longD
  obtain ⟨F, compiled, reads, defaults, balanced⟩ :=
    exists_balanced_literal_padding pad.included pad.spare pad.outside pad.half pad.room
  let base (X : Edge n → Bool) (t : ↥B) := (wires t).elim id X
  let prepare (X : Edge n → Bool) := F (base X)
  have bit (t : ↥B) : Cb (Edge n) 1 (fun X => base X t) := by
    cases h : wires t with
    | inl a => simpa [base, h] using Cb.const a
    | inr e => simpa [base, h] using (Cb.var e).mono (by decide : 0 ≤ 1)
  have prepBase : Cmp (Edge n) ↥B B.card base := by
    simpa only [Fintype.card_coe, Nat.mul_one] using Cmp.ofBits bit
  have prep : Cmp (Edge n) ↥D (2*D.card) prepare :=
    (Cmp.comp prepBase compiled).mono (by have := Finset.card_le_card pad.included; omega)
  have possible : Satisfiable (perfectCNF D) := by
    obtain ⟨x, valid⟩ := possibleB
    obtain ⟨y, fit, _, _⟩ := pad.extendCover x valid
    exact ⟨y, fit⟩
  refine ⟨D, prepare, size, connected, logarithmic, even, degreeD, possible, prep,
    fun X => balanced (base X), ?_⟩
  intro X
  rw [decides X]
  constructor
  · rintro ⟨flags, valid, allow⟩
    obtain ⟨lift, fit, agreement, avoid⟩ := pad.extendCover flags valid
    refine ⟨lift, fit, fun t used => ?_⟩
    by_cases original : t.val ∈ B
    · let b : ↥B := ⟨t.val,original⟩
      have same : boardEmbedding pad.included b = t := Subtype.ext rfl
      have selected := congrFun agreement b
      change lift (boardEmbedding pad.included b) = flags b at selected
      rw [same, used] at selected
      have enabled := allow b selected.symm
      simpa only [prepare, same, base, enabled] using reads (base X) b
    · have absent : t.val ∉ pad.spare := by
        intro mem
        cases used.symm.trans (avoid t mem)
      exact defaults (base X) t original absent
  · rintro ⟨lift, fit, allow⟩
    refine ⟨lift ∘ boardEmbedding pad.included, pad.restrictCover lift fit, fun t used => ?_⟩
    have enabled := allow (boardEmbedding pad.included t) used
    change F (base X) (boardEmbedding pad.included t) = true at enabled
    rw [reads] at enabled
    exact enabled

end PEqualNP.ResolutionCover.RationalSimulation
