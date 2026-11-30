import CodeBoardGap
import FlexibleRows
import BoardComponents
import OptimizerSum

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP L032)
open PerfectCover (Triple perfectCNF boardEmbedding)
open ConnectedGap (BoardConnected Component componentBoard componentIncl component_subset
  component_count_le component_card_le component_connected restrictComponent combineComponents
  satisfies_components_iff satisfies_combine_iff restrictComponent_combine weightedScore_components
  sum_component_card)
open FlexibleGap BinaryWeights ExplicitReal Polytope
open scoped BigOperators

/-- Only boards where each row can be selected and omitted are queried. -/
def OneTwoFlexibleErrorOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → AllRowsFlexible B → NoShort (B.card.log2/2) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ 1024*ε ≤ B.card ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

noncomputable def flexibleLiftPolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  componentSumPolynomial p + 4*Polynomial.X + 4

/-- Optimizing the flexible components and adding the mandatory weights
preserves the error per row, and counts only flexible rows toward the error. -/
theorem optimizer_from_flexible_components {p : Polynomial ℕ} (opt : OneTwoFlexibleErrorOptimizers p)
    (B : Finset Triple) (long : NoShort (B.card.log2/2) B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (D : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound D ((flexibleLiftPolynomial p).eval B.card) ∧
        1024*ε ≤ (flexibleRows B).card ∧ ApproximatesOneTwo B (fun w => eval D w D.output) ε := by
  classical
  let A := flexibleRows B
  let C := componentBoard A
  let tap (k : Component A) : ↥(C k) → ↥B := flexibleIncl B ∘ componentIncl A k
  let allowed (w : ↥B → ℝ) := ∀ t, w t = 1 ∨ w t = 2
  have A_le : A.card ≤ B.card := Finset.card_le_card (flexible_subset B)
  have comp_le (k : Component A) : (C k).card ≤ B.card := (component_card_le A k).trans A_le
  have subboard (k : Component A) : C k ⊆ B := (component_subset A k).trans (flexible_subset B)
  have local_flexible (k : Component A) : AllRowsFlexible (C k) := by
    intro t
    obtain ⟨⟨yes,yesFit,hit⟩,⟨no,noFit,miss⟩⟩ := flexibleRows_all B (componentIncl A k t)
    exact ⟨⟨restrictComponent A k yes,(satisfies_components_iff A yes).mp yesFit k,hit⟩,
      ⟨restrictComponent A k no,(satisfies_components_iff A no).mp noFit k,miss⟩⟩
  have local_possible (k : Component A) : Satisfiable (perfectCNF (C k)) := by
    obtain ⟨flags,valid⟩ := possible
    let reduced := restrictFlexible B flags
    exact ⟨restrictComponent A k reduced,
      (satisfies_components_iff A reduced).mp (restrictFlexible_satisfies valid) k⟩
  have local_long (k : Component A) : NoShort ((C k).card.log2/2) (C k) := by
    have mono : (C k).card.log2 ≤ B.card.log2 := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) (comp_le k)
    intro l cap cycle
    obtain ⟨rows,labels,distinctRows,distinctLabels,steps⟩ := cycle
    exact long l (cap.trans (Nat.div_le_div_right mono))
      ⟨rows,labels,distinctRows,distinctLabels,fun j => ⟨subboard k (steps j).1,(steps j).2⟩⟩
  have local_degree (k : Component A) (i : Fin 3) (j : ℕ) : (degreeFiber (C k) i j).card ≤ 3 := by
    apply (Finset.card_le_card ?_).trans (degree i j)
    intro t ht
    obtain ⟨member,label⟩ := mem_degreeFiber.mp ht
    exact mem_degreeFiber.mpr ⟨subboard k member,label⟩
  have parts (k : Component A) := opt (C k) (component_connected A k) (local_flexible k)
    (local_long k) (local_degree k) (local_possible k)
  choose sizes programs error costs exactError approx using parts
  let estimate (k : Component A) (w : ↥B → ℝ) := eval (programs k) (w ∘ tap k) (programs k).output
  let index := (Fintype.equivFin (Component A)).symm
  obtain ⟨_,total,totalCost,totalReads⟩ := exists_polynomial_circuit_sum_on
    (T:=B.card) (fun i => ↥(C (index i))) (fun i => tap (index i)) p
    (fun i => (C (index i)).card) ((component_count_le A).trans A_le) (fun i => comp_le (index i))
    (fun i => estimate (index i)) allowed
    (fun i => ⟨sizes (index i),programs (index i),costs (index i),fun _ _ => rfl⟩)
  let fixedIndex := (Fintype.equivFin ↥(forcedRows B)).symm
  let forcedTap (t : ↥(forcedRows B)) := boardEmbedding (forced_subset B) t
  obtain ⟨s,D,cost,reads⟩ := exists_circuit_add_input_sum total totalCost (fun i => forcedTap (fixedIndex i))
  have finalCost : DescriptionBound D ((flexibleLiftPolynomial p).eval B.card) := by
    apply descriptionBound_le cost
    have forceLe := Finset.card_le_card (forced_subset B)
    simp [flexibleLiftPolynomial]
    omega
  have finalReads (w : ↥B → ℝ) (on : allowed w) :
      eval D w D.output = forcedWeight B w + ∑ k, estimate k w := by
    rw [reads, totalReads w on, index.sum_comp (fun k => estimate k w),
      fixedIndex.sum_comp (fun t => w (forcedTap t))]
    exact add_comm _ _
  have errorBound : 1024 * (∑ k, error k) ≤ (A.card : ℝ) := calc
    _ = ∑ k, 1024 * error k := Finset.mul_sum ..
    _ ≤ ∑ k, ((C k).card : ℝ) := Finset.sum_le_sum (fun k _ => exactError k)
    _ = _ := by exact_mod_cast sum_component_card A
  refine ⟨s,D,∑ k, error k,finalCost,errorBound,?_⟩
  intro w on
  have split {flags : ↥B → Bool} (fit : Satisfies flags (perfectCNF B)) :
      weightedScore w (point flags) = forcedWeight B w +
        ∑ k : Component A, weightedScore (w ∘ tap k)
          (point (restrictComponent A k (restrictFlexible B flags))) := by
    rw [weightedScore_flexible w fit, weightedScore_components]
    rfl
  have componentApprox (k : Component A) := approx k (w ∘ tap k) (fun t => on (tap k t))
  constructor
  · intro flags fit
    change weightedScore w (point flags) ≤ eval D w D.output + ∑ k, error k
    rw [split fit, finalReads w on, add_assoc, ← Finset.sum_add_distrib]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro k _
    have reduced := restrictFlexible_satisfies fit
    have valid := (satisfies_components_iff A (restrictFlexible B flags)).mp reduced k
    exact (componentApprox k).1 _ valid
  · choose best bestFits bestScore using fun k => (componentApprox k).2
    let packed := combineComponents A best
    have packedFits := (satisfies_combine_iff A best).mpr bestFits
    let back := liftFlexible B packed
    have backFits := liftFlexible_satisfies possible packedFits
    refine ⟨back,backFits,?_⟩
    change eval D w D.output ≤ weightedScore w (point back) + ∑ k, error k
    rw [finalReads w on, split backFits, add_assoc, ← Finset.sum_add_distrib]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro k _
    rw [show restrictFlexible B back = packed from restrictFlexible_liftFlexible packed,
      restrictComponent_combine]
    exact bestScore k

theorem np_subset_pPoly_iff_flexible_error_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoFlexibleErrorOptimizers p := by
  constructor
  · intro small
    obtain ⟨p,exactOpt⟩ := exact_optimizers_of_ksat3_in_PPoly (small L032.1)
    refine ⟨p,?_⟩
    intro B _ _ _ degree possible
    obtain ⟨s,C,cost,correct⟩ := exactOpt B degree possible
    exact ⟨s,C,0,cost,by norm_num,correct⟩
  · rintro ⟨p,opt⟩
    apply np_subset_pPoly_iff_linear_error_optimizers.mpr
    refine ⟨flexibleLiftPolynomial p,?_⟩
    intro B long degree possible
    obtain ⟨s,D,ε,cost,error,appr⟩ := optimizer_from_flexible_components opt B long degree possible
    have cap : (↑(flexibleRows B).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card (flexible_subset B)
    exact ⟨s,D,ε,cost,error.trans cap,appr⟩

theorem p_ne_np_of_no_flexible_error_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬OneTwoFlexibleErrorOptimizers p) : P ≠ NP := by
  apply p_ne_np_of_no_linear_error_optimizers
  intro p optimizes
  obtain ⟨q,flexible⟩ := np_subset_pPoly_iff_flexible_error_optimizers.mp
    (np_subset_pPoly_iff_linear_error_optimizers.mpr ⟨p,optimizes⟩)
  exact absent q flexible

end PEqualNP.ResolutionCover.RationalSimulation
