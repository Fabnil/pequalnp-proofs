import GlobalSumNegation
import DualRailEliminateNeg
import FlexibleGapTransfer

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

/-- All gates except one are monotone. The remaining gate returns the
complement of the sum of all input coordinates. -/
def UsesOnlySumNegation {V : Type} [Fintype V] {s : ℕ} (C : Circuit V s) : Prop :=
  ∃ inv : Fin s, C.notGates = {inv} ∧ ∀ w, eval C w inv = 1 - ∑ v, w v

/-- A single shared complement of the input sum suffices to compute both
signs of every input. Monotone gates then propagate the two signs of each
original wire with polynomial description size. -/
theorem exists_single_sum_negation_circuit {V : Type} [Fintype V] {s S : ℕ}
    (C : Circuit V s) (bound : DescriptionBound C S) :
    ∃ (r : ℕ) (D : Circuit V r),
      DescriptionBound D (GlobalSumNegation.prefixBudget (Fintype.card V) + 7*S) ∧
      UsesOnlySumNegation D ∧ ∀ w, eval D w D.output = eval C w C.output := by
  let base := GlobalSumNegation.build V
  let taps : NegationElimination.SignedTaps V base.s :=
    ⟨base.pos,base.neg,base.zero,base.minusOne⟩
  have signed (w : V → ℝ) : taps.Valid base.C w :=
    ⟨base.eval_pos w,base.eval_neg w,base.eval_zero w,base.eval_minusOne w⟩
  let D := NegationElimination.graft base.C C taps
  refine ⟨_,D,NegationElimination.graft_descriptionBound base.C C taps base.description bound,?_,?_⟩
  · let inv := NegationElimination.prefixEmb base.s s base.inv
    refine ⟨inv,?_,?_⟩
    · rw [NegationElimination.notGates_graft, base.unique_not]
      simp [inv]
    · intro w
      exact (NegationElimination.eval_graft_prefix base.C C taps w base.inv).trans (base.eval_inv w)
  · intro w
    exact NegationElimination.eval_graft_output base.C C taps w (signed w)

noncomputable def sumNegationLevels (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (n+1)).image fun (k : ℕ) => 1-(n:ℝ)-(k:ℝ)

theorem card_sumNegationLevels_le (n : ℕ) : (sumNegationLevels n).card ≤ n+1 := by
  classical
  unfold sumNegationLevels
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem sumNegation_mem_levels_of_oneTwo {V : Type} [Fintype V] (w : V → ℝ)
    (allowed : ∀ v, w v = 1 ∨ w v = 2) :
    1 - ∑ v, w v ∈ sumNegationLevels (Fintype.card V) := by
  classical
  let high := (Finset.univ : Finset V).filter (fun v => w v = 2)
  have count : high.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.filter_subset (fun v => w v = 2) Finset.univ)
  have weight : (∑ v, w v) = (Fintype.card V : ℝ) + (high.card : ℝ) := calc
    _ = ∑ v, ((1:ℝ) + if w v = 2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases allowed v with one | two
      · norm_num [one]
      · norm_num [two]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [high]
  unfold sumNegationLevels
  refine Finset.mem_image.mpr ⟨high.card, Finset.mem_range.mpr (Nat.lt_succ_of_le count),?_⟩
  rw [weight]
  ring

/-- An interval with distinct ordered endpoints cannot have the same
complement of the input sum at its endpoints. -/
theorem eq_of_ordered_of_sumNegation_eq {V : Type} [Fintype V] {w z : V → ℝ}
    (ordered : w ≤ z) (same : (1 - ∑ v, w v) = 1 - ∑ v, z v) : w = z := by
  have sums : (∑ v, w v) = ∑ v, z v := by linarith only [same]
  funext v
  exact (Finset.sum_eq_sum_iff_of_le (fun v _ => ordered v)).mp sums v (Finset.mem_univ _)

end PEqualNP.ResolutionCover.ExplicitReal

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open PerfectCover (Triple perfectCNF)
open ConnectedGap (BoardConnected)
open FlexibleGap (AllRowsFlexible)
open BinaryWeights (ApproximatesOneTwo)
open ExplicitReal

def OneTwoSumNegationErrorOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → AllRowsFlexible B → NoShort (B.card.log2/2) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ UsesOnlySumNegation C ∧ 1024*ε ≤ B.card ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

noncomputable def oneSumNegationBudget (p : Polynomial ℕ) : Polynomial ℕ :=
  10*Polynomial.X+4+7*p

/-- The sole inversion of the global sum retains the full nonuniform
complexity of approximate optimization on the high-girth boards. -/
theorem np_subset_pPoly_iff_single_sum_negation_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoSumNegationErrorOptimizers p := by
  rw [np_subset_pPoly_iff_flexible_error_optimizers]
  constructor
  · rintro ⟨p,opt⟩
    refine ⟨oneSumNegationBudget p,?_⟩
    intro B connected varying long degree sat
    obtain ⟨s,C,ε,cost,radius,appr⟩ := opt B connected varying long degree sat
    obtain ⟨r,D,size,one,output⟩ := exists_single_sum_negation_circuit C cost
    have same : (fun w => eval D w D.output) = (fun w => eval C w C.output) := funext output
    have description : DescriptionBound D ((oneSumNegationBudget p).eval B.card) := by
      simpa [oneSumNegationBudget, GlobalSumNegation.prefixBudget] using size
    exact ⟨r,D,ε,description,one,radius,same.symm ▸ appr⟩
  · rintro ⟨p,opt⟩
    refine ⟨p,?_⟩
    intro B connected varying long degree sat
    obtain ⟨s,C,ε,cost,_,radius,appr⟩ := opt B connected varying long degree sat
    exact ⟨s,C,ε,cost,radius,appr⟩

theorem p_ne_np_of_no_single_sum_negation_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoSumNegationErrorOptimizers p) : P ≠ NP := by
  apply p_ne_np_of_no_flexible_error_optimizers
  intro p opt
  obtain ⟨q,one⟩ := np_subset_pPoly_iff_single_sum_negation_optimizers.mp
    (np_subset_pPoly_iff_flexible_error_optimizers.mpr ⟨p,opt⟩)
  exact absent q one

end PEqualNP.ResolutionCover.RationalSimulation
