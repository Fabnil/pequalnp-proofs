
namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit child child_lt)

variable {V : Type} {s : ℕ}

/-- Variables reachable from a gate through positive affine dependencies or
either operand of a nonlinear gate. -/
def rawVariableSupport (C : Circuit V s) (g : Fin s) : Set V :=
  match C.gates g with
  | .input i => {i}
  | .affine _ a _ => {v | ∃ j : Fin g.val, 0 < a j ∧ v ∈ rawVariableSupport C (child g j)}
  | .nonlinear _ _ l r => rawVariableSupport C (child g l) ∪ rawVariableSupport C (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem policy_weight_zero_outside_rawSupport (C : Circuit V s) (p : MaxPolicy C)
    (g : Fin s) (v : V) (outside : v ∉ rawVariableSupport C g) :
    (policyPiece C p g).weight v = 0 := by
  rw [policy_weight_step]
  rw [rawVariableSupport] at outside
  cases gate : C.gates g with
  | input i =>
    have different : v ≠ i := by simpa [gate] using outside
    simp [AffinePiece.coordinate, different]
  | affine bias a nn =>
    rw [gate] at outside
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases active : 0 < a j
    · have omitted : v ∉ rawVariableSupport C (child g j) := fun member => outside ⟨j, active, member⟩
      rw [policy_weight_zero_outside_rawSupport C p (child g j) v omitted, mul_zero]
    · have zero : a j = 0 := le_antisymm (le_of_not_gt active) (nn j)
      rw [zero, zero_mul]
  | nonlinear f mono l r =>
    rw [gate] at outside
    by_cases left : policyPick C p g = true
    · simp only [left, ↓reduceIte]
      exact policy_weight_zero_outside_rawSupport C p (child g l) v
        (fun member => outside (Or.inl member))
    · simp only [left]
      exact policy_weight_zero_outside_rawSupport C p (child g r) v
        (fun member => outside (Or.inr member))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem policyDisjointBinary_of_raw_supports (C : Circuit V s) (p : MaxPolicy C)
    (arity : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
      C.gates g = .affine bias a nn →
      ((Finset.univ : Finset (Fin g.val)).filter (fun i => 0 < a i)).card ≤ 2)
    (disjoint : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
      C.gates g = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j →
        Disjoint (rawVariableSupport C (child g i)) (rawVariableSupport C (child g j))) :
    PolicyDisjointBinary C p := by
  refine ⟨arity, ?_⟩
  intro g bias a nn gate i j distinct ai aj v
  by_cases first : v ∈ rawVariableSupport C (child g i)
  · have apart := Set.disjoint_left.mp (disjoint g bias a nn gate i j distinct ai aj)
    exact Or.inr (policy_weight_zero_outside_rawSupport C p (child g j) v (apart first))
  · exact Or.inl (policy_weight_zero_outside_rawSupport C p (child g i) v first)

end PEqualNP.ResolutionCover.Assignment
