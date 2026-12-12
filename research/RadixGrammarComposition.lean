import Mathlib

namespace PEqualNP.Research.RadixGrammarComposition

/-- Consecutive affine floor divisions combine into one affine floor division. -/
theorem composeFloors (x a b d e : ℕ) (hd : 0 < d) :
    ((x + a) / d + b) / e = (x + a + d * b) / (d * e) := by
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left (x + a) b hd]

/-- A floor map whose denominator is at least the domain length has at most two outputs. -/
theorem twoFloorValues (base x offset divisor : ℕ)
    (oldFits : x < base) (divisorLarge : base ≤ divisor) :
    (x + offset) / divisor = offset / divisor ∨
      (x + offset) / divisor = offset / divisor + 1 := by
  have divisorPos : 0 < divisor := by omega
  have lower : offset / divisor ≤ (x + offset) / divisor :=
    Nat.div_le_div_right (by omega)
  have upper : (x + offset) / divisor ≤ offset / divisor + 1 := by
    calc
      (x + offset) / divisor ≤ (offset + divisor * 1) / divisor :=
        Nat.div_le_div_right (by rw [Nat.mul_one]; omega)
      _ = offset / divisor + 1 := Nat.add_mul_div_left _ _ divisorPos
  omega

/-- Pull back the unique switch of a two-value right product through a floor map. -/
theorem floorSwitch (x offset divisor switch : ℕ) (divisorPos : 0 < divisor) :
    switch ≤ (x + offset) / divisor ↔ switch * divisor - offset ≤ x := by
  rw [Nat.le_div_iff_mul_le divisorPos]
  omega

end PEqualNP.Research.RadixGrammarComposition

#print axioms PEqualNP.Research.RadixGrammarComposition.composeFloors
#print axioms PEqualNP.Research.RadixGrammarComposition.twoFloorValues
#print axioms PEqualNP.Research.RadixGrammarComposition.floorSwitch
