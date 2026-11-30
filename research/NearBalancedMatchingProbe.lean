import MatchingGapCostCore
import ProjectedUnitPadding
import DensePaddingSupply
import PolynomialCliqueTransfer

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (enabled)
open ConnectedGap (BoardConnected connect_with_unused_padding exists_dense_padding_supply)
open MatchingStarCNF (MatchingDecision MatchingMissingEdgesAtLeast exists_matching_gap_cost_core)
open MinPlus (zeroCosts)
open PerfectCover (Triple boardEmbedding perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

/-- With binary costs, the number of unit costs lies between half the board
and half plus `width`. -/
def UpperBinaryCostBand (B : Finset Triple) (width : ℕ) (allow : ↥B → Bool) : Prop :=
  ((B.card/2 : ℕ) : ℝ) ≤ (∑ t, zeroCosts allow t) ∧
    (∑ t, zeroCosts allow t) ≤ ((B.card/2+width : ℕ) : ℝ)

/-- Extend the anchored matching probes using fixed costs on the unused half. -/
theorem extend_anchored_matching_gap_probe_with_spares {m : ℕ} {A B D : Finset Triple}
    (σ : ↥A → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (τ : ↥B → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (E : ConnectedGap.FixedCoverExtension A B) (pad : ConnectedGap.UnusedPadding B D)
    (aSat : Satisfiable (perfectCNF A))
    (aMass : ∀ X, (∑ t, zeroCosts (enabled σ X) t) ≤ (Fintype.card (Edge (m+1)) : ℝ))
    (aYes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF A) ∧
      weightedScore (zeroCosts (enabled σ X)) (point flags) = 0)
    (aNo : ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF A) →
      (d : ℝ) ≤ weightedScore (zeroCosts (enabled σ X)) (point flags))
    (bMass : ∀ X, (∑ t, zeroCosts (enabled τ X) t) = (∑ t, zeroCosts (enabled σ X) t)+1)
    (bScore : ∀ X flags, Satisfies flags (perfectCNF B) →
      weightedScore (zeroCosts (enabled τ X)) (point flags) =
        weightedScore (zeroCosts (enabled σ X)) (point (E.restrict flags))+1) :
    ∃ wires : ↥D → Bool ⊕ Fin (Fintype.card (Edge (m+1))),
      (∀ t : ↥D, t.val ∈ pad.spare → wires t = .inl false) ∧
      Satisfiable (perfectCNF D) ∧
      (∀ X, UpperBinaryCostBand D (Fintype.card (Edge (m+1))+1) (enabled wires X)) ∧
      (∀ X flags, Satisfies flags (perfectCNF D) →
        1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags)) ∧
      (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF D) ∧
        weightedScore (zeroCosts (enabled wires X)) (point flags) = 1) ∧
      ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF D) →
        (d : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags) := by
  let wires : ↥D → Bool ⊕ Fin (Fintype.card (Edge (m+1))) := extendCostWires τ pad.spare
  have reads := extendCostWires_reads pad.included τ pad.spare
  have defaults := extendCostWires_default (B := D) τ pad.spare
  have possible : Satisfiable (perfectCNF D) := by
    obtain ⟨flags, valid⟩ := E.satisfiable aSat
    obtain ⟨lift, fit, _, _⟩ := pad.extendCover flags valid
    exact ⟨lift, fit⟩
  refine ⟨wires, ?_, possible, ?_, ?_, ?_, ?_⟩
  · intro t spare
    have fresh : t.val ∉ B := (Finset.mem_sdiff.mp (pad.outside spare)).2
    simp [wires, extendCostWires, fresh, spare]
  · intro X
    unfold UpperBinaryCostBand
    rw [show enabled wires X = enabled (extendCostWires τ pad.spare) X from rfl,
      extendCostWires_sum pad.included τ pad.spare pad.outside, bMass, pad.half]
    have clean : 0 ≤ ∑ t, zeroCosts (enabled σ X) t := Finset.sum_nonneg (fun t _ => by
      cases bit : enabled σ X t <;> simp [zeroCosts, bit])
    constructor
    · linarith only [clean]
    · push_cast
      linarith only [aMass X]
  · intro X flags valid
    have lift := padded_literal_cover_lower pad (enabled τ X) (enabled wires X) (reads X) flags
    rw [bScore X _ (pad.restrictCover flags valid)] at lift
    apply le_trans _ lift
    apply le_add_of_nonneg_left
    apply Finset.sum_nonneg
    intro t _
    cases x : enabled σ X t <;> cases y : E.restrict (flags ∘ boardEmbedding pad.included) t <;>
      simp [zeroCosts, point, x, y]
  · intro X yes
    obtain ⟨flags, valid, value⟩ := aYes X yes
    have fit := E.extend_satisfies valid
    obtain ⟨lift, liftFit, same⟩ := exists_padded_literal_cover_same_cost pad (enabled τ X)
      (enabled wires X) (reads X) (defaults X) fit
    refine ⟨lift, liftFit, ?_⟩
    rw [same, bScore X _ fit, E.restrict_extend, value, zero_add]
  · intro d X rejected flags valid
    have fit := pad.restrictCover flags valid
    have paid := padded_literal_cover_lower pad (enabled τ X) (enabled wires X) (reads X) flags
    rw [bScore X _ fit] at paid
    have lower := aNo d X rejected _ (E.restrict_satisfies fit)
    linarith only [lower, paid]

/-- The anchored probes without retaining their values on the spare rows. -/
theorem extend_anchored_matching_gap_probe {m : ℕ} {A B D : Finset Triple}
    (σ : ↥A → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (τ : ↥B → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (E : ConnectedGap.FixedCoverExtension A B) (pad : ConnectedGap.UnusedPadding B D)
    (aSat : Satisfiable (perfectCNF A))
    (aMass : ∀ X, (∑ t, zeroCosts (enabled σ X) t) ≤ (Fintype.card (Edge (m+1)) : ℝ))
    (aYes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF A) ∧
      weightedScore (zeroCosts (enabled σ X)) (point flags) = 0)
    (aNo : ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF A) →
      (d : ℝ) ≤ weightedScore (zeroCosts (enabled σ X)) (point flags))
    (bMass : ∀ X, (∑ t, zeroCosts (enabled τ X) t) = (∑ t, zeroCosts (enabled σ X) t)+1)
    (bScore : ∀ X flags, Satisfies flags (perfectCNF B) →
      weightedScore (zeroCosts (enabled τ X)) (point flags) =
        weightedScore (zeroCosts (enabled σ X)) (point (E.restrict flags))+1) :
    ∃ wires : ↥D → Bool ⊕ Fin (Fintype.card (Edge (m+1))),
      Satisfiable (perfectCNF D) ∧
      (∀ X, UpperBinaryCostBand D (Fintype.card (Edge (m+1))+1) (enabled wires X)) ∧
      (∀ X flags, Satisfies flags (perfectCNF D) →
        1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags)) ∧
      (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF D) ∧
        weightedScore (zeroCosts (enabled wires X)) (point flags) = 1) ∧
      ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF D) →
        (d : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags) := by
  obtain ⟨wires, _, facts⟩ :=
    extend_anchored_matching_gap_probe_with_spares σ τ E pad aSat aMass aYes aNo bMass bScore
  exact ⟨wires, facts⟩

/-- A single board supports the perfect-matching promise with minimum one on
YES and at least `d+1` when each perfect matching needs `d` forbidden edges.
All probes use fixed constants and individual allowed-edge bits. -/
theorem exists_near_balanced_matching_gap_probe (m r : ℕ) (evenVertices : Even (m+1))
    (rLarge : 24 ≤ r) (sourceFits : 3234*(m+1)^2 ≤ 3^r) :
    ∃ (D : Finset Triple) (wires : ↥D → Bool ⊕ Fin (Fintype.card (Edge (m+1)))),
      12^r ≤ D.card ∧ D.card ≤ 250*12^r ∧ BoardConnected D ∧ NoShort (D.card.log2/2) D ∧
      Even D.card ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      (∀ X, UpperBinaryCostBand D (Fintype.card (Edge (m+1))+1) (enabled wires X)) ∧
      (∀ X flags, Satisfies flags (perfectCNF D) →
        1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags)) ∧
      (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF D) ∧
        weightedScore (zeroCosts (enabled wires X)) (point flags) = 1) ∧
      ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF D) →
        (d : ℝ)+1 ≤ weightedScore (zeroCosts (enabled wires X)) (point flags) := by
  obtain ⟨A, σ, _, aSize, aGirth, aSpare, aDeg, aSat, aMass, aYes, aNo⟩ :=
    exists_matching_gap_cost_core m evenVertices (2*r) (by omega)
  have aCap : A.card ≤ 12^r := calc
    _ ≤ 3234*4^r*(m+1)^2 := by
      simpa only [pow_mul (2 : ℕ) 2 r, show (2 : ℕ)^2 = 4 by decide] using aSize
    _ = (3234*(m+1)^2)*4^r := by ring
    _ ≤ 3^r*4^r := Nat.mul_le_mul_right _ sourceFits
    _ = _ := by rw [← mul_pow]; norm_num
  obtain ⟨B, τ, E, bSize, bGirth, bSpare, bDeg, bMass, bScore⟩ :=
    exists_anchored_cost_wires (12^r) σ aGirth aSpare aDeg
  obtain ⟨s, P, pCover, pSize, sCap, pBanks, pValid, pSpare, pGirth, pDeg⟩ :=
    exists_dense_padding_supply (B.card+1) r (by omega)
  obtain ⟨D, ⟨pad⟩, dPos, dSize, dEven, connected, dLong, dDeg⟩ :=
    connect_with_unused_padding B P (by omega) (pBanks 0) pValid bSpare pSpare bGirth pGirth bDeg pDeg
  have subsetSize := Finset.card_le_card pad.included
  have pPowLe : (4 : ℕ)^r ≤ 12^r := Nat.pow_le_pow_left (by decide) _
  have twelvePos : 0 < (12 : ℕ)^r := by positivity
  have upper : D.card ≤ 250*12^r := by omega
  have expCap : 250*12^r ≤ 16^r := calc
    _ = (250*12^24)*12^(r-24) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le rLarge]
    _ ≤ 16^24*16^(r-24) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le rLarge]
  have girth : NoShort (D.card.log2/2) D :=
    noShort_of_card_le_pow (ne_of_gt dPos) (by decide : 0 < 2) (by
      have power := upper.trans expCap
      convert power using 1
      rw [show 2*(2*r) = 4*r by omega, pow_mul]
      norm_num) dLong
  obtain ⟨wires, possible, band, positive, yes, no⟩ :=
    extend_anchored_matching_gap_probe σ τ E pad aSat aMass aYes aNo bMass bScore
  exact ⟨D, wires, by omega, upper, connected, girth, dEven, dDeg, possible,
    band, positive, yes, no⟩

end PEqualNP.ResolutionCover.RationalSimulation
