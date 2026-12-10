import Mathlib

namespace PEqualNP.Research.ClockFibreDecoration

theorem constantOnUpperFiber {n m : ℕ} (upper : Fin n → Fin m)
    (tailBit : Fin n → Bool)
    (plainOrder : ∀ x y, x < y → upper x = upper y →
      (tailBit x).toNat ≤ (tailBit y).toNat)
    (flippedOrder : ∀ x y, x < y → upper x = upper y →
      (!tailBit x).toNat ≤ (!tailBit y).toNat) :
    ∀ x y, upper x = upper y → tailBit x = tailBit y := by
  have increasingCase (x y : Fin n) (earlier : x < y)
      (sameUpper : upper x = upper y) : tailBit x = tailBit y := by
    have forward := plainOrder x y earlier sameUpper
    have backward := flippedOrder x y earlier sameUpper
    cases hx : tailBit x <;> cases hy : tailBit y <;> simp_all
  intro x y sameUpper
  rcases lt_trichotomy x y with earlier | equal | later
  · exact increasingCase x y earlier sameUpper
  · exact congrArg tailBit equal
  · exact (increasingCase y x later sameUpper.symm).symm

end PEqualNP.Research.ClockFibreDecoration

#print axioms PEqualNP.Research.ClockFibreDecoration.constantOnUpperFiber
