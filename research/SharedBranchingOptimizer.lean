import DegreeTwoComponents
import BranchingScoreExpr
import GroupedWeightSums
import OptimizerSum

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open ConnectedGap
open ExplicitReal SharedMaxAdd
open scoped BigOperators

/-- The output is a maximum perfect-cover score for every vector of real weights. -/
def ExactWeightOptimizer (B : Finset Triple) (value : (↥B → ℝ) → ℝ) : Prop :=
  ∀ w, (∀ flags, Satisfies flags (perfectCNF B) → weightedScore w (point flags) ≤ value w) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ value w = weightedScore w (point flags)

private theorem flip_injective (base : Bool) : Function.Injective (fun flip : Bool =>
    if flip then !base else base) := by
  intro i j same
  cases base <;> cases i <;> cases j <;> simp_all

/-- The orientation totals are shared by all branches. Processing a degree-three
coordinate across the boundary of the assigned components adds at most two
new component totals and at most doubles the number of possible branches. -/
theorem exact_shared_optimizer_of_degreeThree_count
    (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (C : Circuit ↥B s), UnitMaxAffine C ∧
      DescriptionBound C (6*B.card+84*2^(degreeThreeLabels B).card+3) ∧
      ExactWeightOptimizer B (fun w => eval C w C.output) := by
  classical
  obtain ⟨base,baseFit⟩ := possible
  let I := DegreeTwoComponent B
  let L := ↥(degreeThreeLabels B)
  let W := {flags : ↥B → Bool // Satisfies flags (perfectCNF B)}
  have nonemptyI : Nonempty I := degreeTwoComponents_nonempty B connected
  have nonemptyW : Nonempty W := ⟨⟨base,baseFit⟩⟩
  let index : ↥B → I := degreeTwoIndex B
  let row (l : L) (i : Fin 3) := degreeThreeLabelRows B l i
  let rows (l : L) (i : Fin 3) : I := index (row l i)
  let mode (a : W) : I → Bool := degreeTwoMode B base a.val baseFit a.property
  have restore (a : W) (t : ↥B) :
      a.val t = (if mode a (index t) then !base t else base t) := by
    exact (flagsOfDegreeTwoMode_reconstruct B base a.val baseFit a.property t).symm
  have selected (a : W) (l : L) : ∃! j : Fin 3, a.val (row l j) = true :=
    degreeThreeLabelRows_select_unique B a.val a.property l
  let pick (a : W) (l : L) : Fin 3 := Classical.choose (selected a l)
  have pick_iff (a : W) (l : L) (j : Fin 3) :
      a.val (row l j) = true ↔ pick a l = j := by
    have spec := Classical.choose_spec (selected a l)
    refine ⟨fun h => (spec.2 j h).symm, fun h => ?_⟩
    rw [← h]
    exact spec.1
  have agreement (a b : W) (t : ↥B) :
      mode a (index t) = mode b (index t) ↔ a.val t = b.val t := by
    rw [restore a t,restore b t]
    exact (flip_injective (base t)).eq_iff.symm
  have all_rows (a b : W) (l : L) (same : pick a l = pick b l) (j : Fin 3) :
      mode a (rows l j) = mode b (rows l j) := by
    apply (agreement a b (row l j)).mpr
    apply Bool.eq_iff_iff.mpr
    rw [pick_iff a l j, pick_iff b l j, same]
  have status (a b : W) (l : L) (j : Fin 3)
      (same : mode a (rows l j) = mode b (rows l j)) :
      (pick a l = j ↔ pick b l = j) := by
    rw [← pick_iff a l j, ← pick_iff b l j, (agreement a b (row l j)).mp same]
  have boundary (S : Finset I) (nonempty : S.Nonempty) (proper : S ≠ Finset.univ) :
      ∃ l j k, rows l j ∈ S ∧ rows l k ∉ S :=
    exists_degreeThree_boundary B connected degree S nonempty proper
  obtain ⟨e,cap,optimizes⟩ := @exists_branching_score_expr I L W inferInstance inferInstance
    nonemptyI nonemptyW rows pick mode boundary all_rows status
  obtain ⟨t,P,tap,allowed,size,sums⟩ :=
    exists_grouped_weight_circuit Finset.univ (selectingGroup index base)
  obtain ⟨s,C,unit,desc,value⟩ := exists_graft_expr P allowed tap e
  have cap' : e.size ≤ 28*2^(degreeThreeLabels B).card := by simpa [L] using cap
  have final_budget : 3*(t+e.size) ≤ 6*B.card+84*2^(degreeThreeLabels B).card+3 := by
    have t_eq : t=2*B.card+1 := by simpa using size
    omega
  refine ⟨s,C,unit,descriptionBound_le desc final_budget,?_⟩
  intro w
  let weight (j : I × Bool) := eval P w (tap j)
  have actual (a : W) : (∑ i, weight (i,mode a i)) = weightedScore w (point a.val) := by
    rw [weightedScore_eq_grouped index base a.val (mode a) w (restore a)]
    exact Finset.sum_congr rfl fun i _ => by simpa only [weight] using sums w (i,mode a i)
  obtain ⟨upper,a,best⟩ := optimizes weight
  have atWeight : eval C w C.output = e.eval weight := value w
  constructor
  · intro flags fit
    change weightedScore w (point flags) ≤ eval C w C.output
    rw [atWeight, ← actual ⟨flags,fit⟩]
    exact upper ⟨flags,fit⟩
  · exact ⟨a.val,a.property,atWeight.trans (best.trans (actual a))⟩

/-- With at most log₂ T degree-three coordinates, the exact optimizer has
a linear description, including its references and rational parameters. -/
theorem exact_shared_optimizer_of_logarithmic_degreeThree
    (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B))
    (thin : (degreeThreeLabels B).card ≤ B.card.log2) :
    ∃ (s : ℕ) (C : Circuit ↥B s), UnitMaxAffine C ∧ DescriptionBound C (90*B.card+3) ∧
      ExactWeightOptimizer B (fun w => eval C w C.output) := by
  obtain ⟨s,C,unit,desc,sound⟩ := exact_shared_optimizer_of_degreeThree_count B connected degree possible
  have nonzero : B.card ≠ 0 := (Finset.card_pos.mpr connected.1).ne'
  have power : 2^(degreeThreeLabels B).card ≤ B.card :=
    (Nat.pow_le_pow_right (by decide) thin).trans (Nat.log2_self_le nonzero)
  exact ⟨s,C,unit,descriptionBound_le desc (by omega),sound⟩

end PEqualNP.ResolutionCover.RationalSimulation
