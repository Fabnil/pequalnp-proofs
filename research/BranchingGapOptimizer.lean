import BranchingCoverCount
import MaxCoverCircuits
import OptimizerSum

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open ExplicitReal BinaryWeights
open ConnectedGap (BoardConnected perfectCovers mem_perfectCovers degreeThreeLabels card_perfectCovers_le)

/-- Each degree-three coordinate contributes at most one extra bit to the
index of an exact cover, so a maximum over the covers has an explicit budget. -/
theorem exact_optimizer_of_degreeThree_count (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (D : Circuit ↥B s),
      DescriptionBound D (2^(1+(degreeThreeLabels B).card)*(B.card+3)) ∧
      ApproximatesOneTwo B (fun w => eval D w D.output) 0 := by
  classical
  obtain ⟨b,fit⟩ := possible
  let F := perfectCovers B
  let E := Fintype.equivFin ↥F
  let listed (i : Fin (Fintype.card ↥F)) := (E.symm i).val
  have positive : 0 < Fintype.card ↥F := @Fintype.card_pos _ _ ⟨b,mem_perfectCovers.mpr fit⟩
  have valid (i : Fin (Fintype.card ↥F)) := mem_perfectCovers.mp (E.symm i).property
  have complete (flags : ↥B → Bool) (validFlags : flags ∈ F) : ∃ i, listed i = flags := by
    exact ⟨E ⟨flags,validFlags⟩,congrArg Subtype.val (E.symm_apply_apply ⟨flags,validFlags⟩)⟩
  obtain ⟨s,D,cost,exactScore⟩ := exists_listed_cover_optimizer B listed positive valid
    (fun flags h => complete flags (mem_perfectCovers.mpr h))
  have cap : Fintype.card ↥F ≤ 2^(1+(degreeThreeLabels B).card) := by
    simpa only [Fintype.card_coe] using card_perfectCovers_le B connected degree
  exact ⟨s,D,descriptionBound_le cost (Nat.mul_le_mul_right _ cap),exactScore⟩

noncomputable def logarithmicDegreeThreeBudget (d : ℕ) : Polynomial ℕ :=
  2 * Polynomial.X^d * (Polynomial.X+3)

/-- For each fixed d, all connected boards with at most d log₂ T coordinates
of degree three have a common polynomial budget for exact optimizers. -/
theorem exact_optimizer_of_logarithmic_degreeThree (d : ℕ) (B : Finset Triple)
    (connected : BoardConnected B) (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (possible : Satisfiable (perfectCNF B)) (thin : (degreeThreeLabels B).card ≤ d*B.card.log2) :
    ∃ (s : ℕ) (D : Circuit ↥B s),
      DescriptionBound D ((logarithmicDegreeThreeBudget d).eval B.card) ∧
      ApproximatesOneTwo B (fun w => eval D w D.output) 0 := by
  obtain ⟨s,D,cost,exactScore⟩ := exact_optimizer_of_degreeThree_count B connected degree possible
  have positive : 0 < B.card := Finset.card_pos.mpr connected.1
  have power : 2^(1+(degreeThreeLabels B).card) ≤ 2*B.card^d := calc
    _ = 2*2^(degreeThreeLabels B).card := by rw [pow_add, pow_one]
    _ ≤ 2*2^(d*B.card.log2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) thin)
    _ = 2*(2^B.card.log2)^d := by rw [Nat.mul_comm d, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_self_le positive.ne') _)
  refine ⟨s,D,descriptionBound_le cost ?_,exactScore⟩
  simp [logarithmicDegreeThreeBudget, Polynomial.eval_mul, Polynomial.eval_pow]
  exact power

end PEqualNP.ResolutionCover.RationalSimulation
