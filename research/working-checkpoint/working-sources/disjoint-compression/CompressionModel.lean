import RobustAssignmentCuts

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly child)

variable {V : Type} {s : ℕ}

/-- Every pair of positive summands of an affine gate uses disjoint raw variables. -/
def RawAffineDisjoint (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      Disjoint (rawVariableSupport C (child g i)) (rawVariableSupport C (child g j))

/-- The binary affine model used by the assignment lower bound. -/
structure BinaryDisjointMax (C : Circuit V s) : Prop where
  maxOnly : MaxOnly C
  arity : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn →
      ((Finset.univ : Finset (Fin g.val)).filter (fun i => 0 < a i)).card ≤ 2
  disjoint : RawAffineDisjoint C

theorem BinaryDisjointMax.policy (C : Circuit V s) (shape : BinaryDisjointMax C)
    (p : MaxPolicy C) : PolicyDisjointBinary C p :=
  policyDisjointBinary_of_raw_supports C p shape.arity shape.disjoint

end PEqualNP.ResolutionCover.Assignment
