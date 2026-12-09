import Mathlib

namespace PEqualNP.Research.AffineModThree

/-- Every power of two has nonzero square modulo three. -/
theorem two_power_squared (n : ℕ) : ((2 : ZMod 3) ^ n) ^ 2 = 1 := by
  calc
    ((2 : ZMod 3) ^ n) ^ 2 = (2 : ZMod 3) ^ (n * 2) := (pow_mul _ _ _).symm
    _ = ((2 : ZMod 3) ^ 2) ^ n := by rw [Nat.mul_comm n 2, pow_mul]
    _ = 1 := by rw [show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]

/-- On cardinalities zero or a power of two, the squared residue is exactly
the nonemptiness bit. -/
theorem squared_cardinality_detects_nonempty (m : ℕ)
    (shape : m = 0 ∨ ∃ n : ℕ, m = 2 ^ n) :
    (m : ZMod 3) ^ 2 = if m = 0 then 0 else 1 := by
  rcases shape with zero | ⟨n, rfl⟩
  · simp [zero]
  · rw [ite_eq_right (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
    simpa using two_power_squared n

end PEqualNP.Research.AffineModThree

#print axioms PEqualNP.Research.AffineModThree.two_power_squared
#print axioms PEqualNP.Research.AffineModThree.squared_cardinality_detects_nonempty
