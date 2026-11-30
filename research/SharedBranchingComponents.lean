import SharedBranchingOptimizer
import BranchingLabelPartition
import UnitCircuitSum

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open ConnectedGap
open ExplicitReal
open scoped BigOperators

private theorem two_pow_add_ge (x y : ℕ) : 2^x+2^y ≤ 1+2^(x+y) := by
  rw [pow_add]
  have hx : (1 : ℤ) ≤ ((2^x : ℕ) : ℤ) := by exact_mod_cast (Nat.one_le_two_pow (n:=x))
  have hy : (1 : ℤ) ≤ ((2^y : ℕ) : ℤ) := by exact_mod_cast (Nat.one_le_two_pow (n:=y))
  have h : (0 : ℤ) ≤ (((2^x : ℕ) : ℤ)-1)*(((2^y : ℕ) : ℤ)-1) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have cap : ((2^x : ℕ) : ℤ)+((2^y : ℕ) : ℤ) ≤ 1+((2^x : ℕ) : ℤ)*((2^y : ℕ) : ℤ) := by
    nlinarith only [h]
  exact_mod_cast cap

private theorem sum_two_pow_le {I : Type} (S : Finset I) (k : I → ℕ) :
    (∑ i ∈ S, 2^(k i))+1 ≤ S.card+2^(∑ i ∈ S, k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S absent ih =>
    have cap := two_pow_add_ge (k i) (∑ j ∈ S, k j)
    rw [Finset.card_insert_of_notMem absent, Finset.sum_insert absent, Finset.sum_insert absent]
    omega

private theorem components_card_le_rows (B : Finset Triple) :
    Fintype.card (Component B) ≤ B.card := by
  have cap : (∑ _ : Component B, 1) ≤ ∑ i : Component B, (componentBoard B i).card :=
    Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (Finset.card_pos.mpr (component_nonempty B i))
  simpa [sum_component_card] using cap

/-- Independent incidence components contribute separate exact optimizers. -/
theorem exact_shared_optimizer_component_budget (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (C : Circuit ↥B s), UnitMaxAffine C ∧
      DescriptionBound C (6*B.card+
        84*(∑ k : Component B, 2^(degreeThreeLabels (componentBoard B k)).card)+
        6*Fintype.card (Component B)+1) ∧
      ExactWeightOptimizer B (fun w => eval C w C.output) := by
  classical
  let cost (i : Component B) :=
    6*(componentBoard B i).card+84*2^(degreeThreeLabels (componentBoard B i)).card+3
  have perComponent (i : Component B) :
      ∃ (s : ℕ) (C : Circuit ↥(componentBoard B i) s), UnitMaxAffine C ∧
        DescriptionBound C (cost i) ∧ ExactWeightOptimizer (componentBoard B i) (fun w => eval C w C.output) :=
    exact_shared_optimizer_of_degreeThree_count _ (component_connected B i)
      (component_degree B i degree) ((satisfiable_components_iff B).mp possible i)
  choose size E unit desc sound using perComponent
  let f (i : Component B) (w : ↥B → ℝ) := eval (E i) (restrictComponent B i w) (E i).output
  have parts (i : Component B) :
      ∃ (s : ℕ) (C : Circuit ↥B s), UnitMaxAffine C ∧ DescriptionBound C (cost i) ∧
        ∀ w, eval C w C.output = f i w := by
    refine ⟨size i,(E i).renameInputs (componentIncl B i),unit_renameInputs (unit i) (componentIncl B i),
      descriptionBound_renameInputs (desc i) (componentIncl B i),?_⟩
    intro w
    exact eval_renameInputs (E i) (componentIncl B i) w (E i).output
  obtain ⟨s,C,hC,costC,value⟩ := exists_unit_circuit_sum cost f parts
  have sum_cost : 1 + (∑ i : Component B, (cost i+3)) =
      6*B.card+84*(∑ k : Component B, 2^(degreeThreeLabels (componentBoard B k)).card)+
        6*Fintype.card (Component B)+1 := by
    simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, sum_component_card, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    ring
  refine ⟨s,C,hC,sum_cost ▸ costC,?_⟩
  intro w
  constructor
  · intro flags fits
    change weightedScore w (point flags) ≤ eval C w C.output
    rw [value w, weightedScore_components]
    exact Finset.sum_le_sum fun i _ => (sound i (restrictComponent B i w)).1 _
      ((satisfies_components_iff B flags).mp fits i)
  · choose flags hold achieves using fun i => (sound i (restrictComponent B i w)).2
    refine ⟨combineComponents B flags,(satisfies_combine_iff B flags).mpr hold,?_⟩
    change eval C w C.output = weightedScore w (point (combineComponents B flags))
    rw [value w, weightedScore_components]
    exact Finset.sum_congr rfl fun i _ => by simpa only [restrictComponent_combine] using achieves i

/-- The bound applies to disconnected boards as well, since the number of
degree-three coordinates splits exactly across their incidence components. -/
theorem exact_shared_optimizer_for_any_board (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (C : Circuit ↥B s), UnitMaxAffine C ∧
      DescriptionBound C (96*B.card+84*2^(degreeThreeLabels B).card+1) ∧
      ExactWeightOptimizer B (fun w => eval C w C.output) := by
  classical
  obtain ⟨s,C,unit,desc,exactness⟩ := exact_shared_optimizer_component_budget B degree possible
  have cap := sum_two_pow_le (Finset.univ : Finset (Component B))
    (fun i => (degreeThreeLabels (componentBoard B i)).card)
  rw [sum_component_degreeThreeLabels_card B, Finset.card_univ] at cap
  have count := components_card_le_rows B
  exact ⟨s,C,unit,descriptionBound_le desc (by omega),exactness⟩

end PEqualNP.ResolutionCover.RationalSimulation
