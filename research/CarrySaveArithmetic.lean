import Mathlib

namespace CarrySaveArithmetic

def bit (a : Bool) : ℕ := if a then 1 else 0

def sumBit (a b c : Bool) : Bool := xor (xor a b) c

def carryBit (a b c : Bool) : Bool := (a && b) || ((xor a b) && c)

theorem full_adder (a b c : Bool) :
    bit a + bit b + bit c = bit (sumBit a b c) + 2 * bit (carryBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem weighted_full_adder (j : ℕ) (a b c : Bool) :
    2 ^ j * bit a + 2 ^ j * bit b + 2 ^ j * bit c =
      2 ^ j * bit (sumBit a b c) + 2 ^ (j + 1) * bit (carryBit a b c) := by
  have h := congrArg (fun s : ℕ => 2 ^ j * s) (full_adder a b c)
  simpa [Nat.mul_add, pow_succ, Nat.mul_assoc] using h

/-- If a position is the new most significant bit, comparison uses just
one gate depending on the corresponding fixed target bit. -/
theorem compare_fixed_bit {r x y : ℕ} (hx : x < r) (hy : y < r) (a b : Bool) :
    decide (r * bit b + y ≤ r * bit a + x) =
      if b then a && decide (y ≤ x) else a || decide (y ≤ x) := by
  cases a <;> cases b <;> simp [bit] <;> omega

end CarrySaveArithmetic
