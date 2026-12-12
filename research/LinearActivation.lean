import Mathlib

namespace PEqualNP.Research.LinearActivation

/-- A homogeneous witness relation always allows zero activation. Activation
one is feasible precisely when the represented Boolean value holds. -/
def Feasible (p : Prop) (b : Bool) : Prop := b = true → p

theorem andActivation (p q : Prop) (parent : Bool) :
    (∃ left right : Bool,
      Feasible p left ∧ Feasible q right ∧ parent = left ∧ parent = right) ↔
      Feasible (p ∧ q) parent := by
  constructor
  · rintro ⟨left, right, hLeft, hRight, eqLeft, eqRight⟩ on
    exact ⟨hLeft (eqLeft.symm.trans on), hRight (eqRight.symm.trans on)⟩
  · intro both
    exact ⟨parent, parent, fun on => (both on).1, fun on => (both on).2, rfl, rfl⟩

/-- In binary affine coordinates, xor enforces the OR gate at activation one
while preserving the all-zero feasible witness. -/
theorem orActivation (p q : Prop) (parent : Bool) :
    (∃ left right : Bool,
      Feasible p left ∧ Feasible q right ∧ parent = (left ^^ right)) ↔
      Feasible (p ∨ q) parent := by
  cases parent with
  | false =>
    constructor
    · intro _ on
      cases on
    · intro _
      exact ⟨false, false, Bool.noConfusion, Bool.noConfusion, rfl⟩
  | true =>
    constructor
    · rintro ⟨left, right, hLeft, hRight, eq⟩ _
      cases left <;> cases right
      · cases eq
      · exact Or.inr (hRight rfl)
      · exact Or.inl (hLeft rfl)
      · cases eq
    · intro on
      rcases on rfl with hp | hq
      · exact ⟨true, false, fun _ => hp, Bool.noConfusion, rfl⟩
      · exact ⟨false, true, Bool.noConfusion, fun _ => hq, rfl⟩

end PEqualNP.Research.LinearActivation

#print axioms PEqualNP.Research.LinearActivation.andActivation
#print axioms PEqualNP.Research.LinearActivation.orActivation
