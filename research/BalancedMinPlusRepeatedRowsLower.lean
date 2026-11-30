import BalancedMinPlusDegreeLower
import MinPlusRepeatFilter
import MonotoneFiniteDisjunction

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open ConnectedGap (BoardConnected)
open MinPlus (Branch MonotoneDecides repeatFilterCost zeroCosts)
open PerfectCover (Triple perfectCNF)
open Polytope (selectedCoordinates)
open MatchingStarCNF (MatchingDecision matchingWires matching_affine_switch_half_board matching_cover_allowed_iff)

/-- On each perfect cover's own cost mask, there is a zero-valued branch
with at most `k` distinct repeated rows. Their multiplicities may be arbitrary. -/
def HasCoverRepeatWitness {B : Finset Triple} {s : ℕ} (C : MinPlus.Circuit ↥B s) (k : ℕ) : Prop :=
  ∀ flags, Satisfies flags (perfectCNF B) → ∃ b : Branch C,
    (C.branchForm b C.output).eval (zeroCosts flags) = 0 ∧
      (C.branchForm b C.output).repeatedRows.card ≤ k

private abbrev DiscountChoices (B : Finset Triple) (k : ℕ) :=
  ↥((Finset.univ : Finset ↥B).powersetCard k)

private theorem card_discountChoices (B : Finset Triple) (k : ℕ) :
    Fintype.card (DiscountChoices B k) = B.card.choose k := by
  change Fintype.card ↥((Finset.univ : Finset ↥B).powersetCard k) = _
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- A union of monotone weighted threshold tests recovers full-cube
feasibility from the balanced zero test and sparse repetition witnesses. -/
theorem monotone_decides_of_balanced_repeat_witness {B : Finset Triple} {s q k n : ℕ}
    (C : MinPlus.Circuit ↥B s) (wires : ↥B → Bool ⊕ Fin n) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : k ≤ q)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (witness : HasCoverRepeatWitness C k) :
    MonotoneDecides (B.card.choose k * (2*s*(q-k+1)^2+1))
      (fun X => CoverInAllowed B (fun t => (wires t).elim id X)) := by
  classical
  let trial (D : DiscountChoices B k) (X : Fin n → Bool) : Prop :=
    C.evalScaled (q+1) (fun t => if (wires t).elim id X then (repeatFilterCost D.val t : ℝ)
      else ((q+1 : ℕ) : ℝ)) C.output ≤ (↑(q-k) : ℝ)
  have compiled (D : DiscountChoices B k) : MonotoneDecides (2*s*(q-k+1)^2) (trial D) := by
    apply MinPlus.monotone_decides_scaled_threshold
    intro t
    unfold repeatFilterCost
    split <;> omega
  obtain ⟨F, valid, mono, correct⟩ := MinPlus.monotone_decides_exists trial compiled
  refine ⟨F, by simpa only [card_discountChoices] using valid, mono, fun X => (correct X).trans ?_⟩
  let allow (t : ↥B) : Bool := (wires t).elim id X
  change (∃ D, trial D X) ↔ CoverInAllowed B allow
  constructor
  · rintro ⟨D, low⟩
    let w (t : ↥B) : ℝ := if allow t then (repeatFilterCost D.val t : ℝ) else ((q+1 : ℕ) : ℝ)
    have size := (Finset.mem_powersetCard.mp D.property).2
    obtain ⟨b, hit⟩ := C.exists_attaining_scaled_branch (q+1) w
    let f := C.branchForm b C.output
    have cheap : (f.repeatProbe D.val q allow : ℝ) ≤ (↑(q-D.val.card) : ℝ) := by
      rw [f.cast_repeatProbe D.val q allow, show f.evalScaled (q+1) w = C.evalScaled (q+1) w C.output
        from hit C.output, size]
      exact low
    obtain ⟨bias, small, permitted⟩ :=
      f.repeatProbe_sound D.val q allow (size.symm ▸ room) (by exact_mod_cast cheap)
    exact ⟨fun t => decide (t ∈ f.support),
      satisfies_of_balanced_zero_branch_support C big half shores degree zeroTest b bias small,
      fun t yes => permitted t (of_decide_eq_true yes)⟩
  · rintro ⟨flags, fit, accepts⟩
    obtain ⟨b, zero, count⟩ := witness flags fit
    let f := C.branchForm b C.output
    let S := selectedCoordinates flags
    have size : S.card = q := (card_selected_eq_of_perfect B flags fit).trans (shores 0)
    obtain ⟨bias, inside⟩ := (f.eval_zeroCosts_eq_zero_iff flags).mp zero
    have contained : f.support ⊆ S := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside t ht⟩
    have repeats : f.repeatedRows ⊆ S := fun t ht => contained ((f.mem_support t).mpr (by
      have many := (f.mem_repeatedRows t).mp ht
      omega))
    obtain ⟨D, guessed, within, card⟩ := Finset.exists_subsuperset_card_eq repeats count (size.symm ▸ room)
    have mem : D ∈ (Finset.univ : Finset ↥B).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩
    refine ⟨⟨D, mem⟩, ?_⟩
    have cheap := f.repeatProbe_complete D S q allow bias contained
      (fun t ht => accepts t (Finset.mem_filter.mp ht).2) within guessed size
    rw [card] at cheap
    have bound : (f.repeatProbe D q allow : ℝ) ≤ (↑(q-k) : ℝ) := by exact_mod_cast cheap
    rw [f.cast_repeatProbe D q allow] at bound
    exact (C.evalScaled_le_branchForm b (q+1) _ C.output).trans bound

/-- At low gate count, one perfect-cover mask forces more than `k`
different repeated rows in every zero-valued affine branch. -/
theorem exists_balanced_matching_board_repeated_rows_lower (m L : ℕ) (evenVertices : Even (m+1))
    (hard : ∀ a, MonotoneDecides a (MatchingDecision m) → L ≤ a) :
    ∃ (B : Finset Triple) (q : ℕ),
      B.card ≤ (22184*262144)*(m+1)^4 ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : MinPlus.Circuit ↥B s),
        (∀ allow, BalancedBinaryCost B (zeroCosts allow) →
          (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow)) →
        ∀ k, k ≤ q →
          (HasCoverRepeatWitness C k → L ≤ B.card.choose k * (2*s*(q-k+1)^2+1)) ∧
          (B.card.choose k * (2*s*(q-k+1)^2+1) < L →
            ∃ flags, Satisfies flags (perfectCNF B) ∧
              (∃ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0) ∧
              ∀ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0 →
                k < (C.branchForm b C.output).repeatedRows.card) := by
  classical
  obtain ⟨B,q,A,tap,rows,connected,girth,big,half,shores,degree,possible,injective,_,projects,_⟩ :=
    matching_affine_switch_half_board m evenVertices
  let edges := (⟨tap, injective⟩ : MatchingStarCNF.Edge (m+1) ↪ ↥B)
  refine ⟨B,q,rows,connected,girth,big,half,shores,degree,possible,?_⟩
  intro s C zeroTest k room
  have lower (witness : HasCoverRepeatWitness C k) : L ≤ B.card.choose k * (2*s*(q-k+1)^2+1) := by
    obtain ⟨F, valid, mono, correct⟩ :=
      monotone_decides_of_balanced_repeat_witness C (matchingWires edges) big half shores degree room zeroTest witness
    exact hard _ ⟨F,valid,mono,fun X => (correct X).trans (matching_cover_allowed_iff edges projects X)⟩
  refine ⟨lower, fun small => ?_⟩
  have absent : ¬ HasCoverRepeatWitness C k := fun witness => (not_le_of_gt small) (lower witness)
  unfold HasCoverRepeatWitness at absent
  push Not at absent
  obtain ⟨flags, fit, many⟩ := absent
  have size := (card_selected_eq_of_perfect B flags fit).trans (shores 0)
  have zero := (zeroTest flags (balanced_zeroCosts_of_allowed_card half size)).mpr ⟨flags,fit,fun _ h => h⟩
  obtain ⟨b, hit⟩ := C.exists_attaining_branch (zeroCosts flags)
  exact ⟨flags, fit, ⟨b, (hit C.output).trans zero⟩, many⟩

end PEqualNP.ResolutionCover.RationalSimulation
