import Mathlib

namespace PEqualNP.Research.PeriodicBinaryCarry

def carry (r x : ℕ) : ℕ :=
  if x < r then x else
  if x < 2 * r then r else
  if x < 3 * r then x - r else 2 * r

def borrow (r x : ℕ) : ℕ :=
  if x < r then 2 * r - 1 else
  if x < 2 * r then x + r else
  if x < 3 * r then 3 * r - 1 else x

def copyOne (r x : ℕ) : ℕ :=
  if x < 2 * r then r - 1 else
  if x < 3 * r then x - r else x

def bits (r : ℕ) (u b : Bool) (tail : ℕ) : ℕ :=
  2 * r * u.toNat + r * b.toNat + tail

theorem carry_mono (r : ℕ) : Monotone (carry r) := by
  intro x y h
  unfold carry
  split_ifs <;> omega

theorem borrow_mono (r : ℕ) : Monotone (borrow r) := by
  intro x y h
  unfold borrow
  split_ifs <;> omega

theorem copyOne_mono (r : ℕ) : Monotone (copyOne r) := by
  intro x y h
  unfold copyOne
  split_ifs <;> omega

theorem carry_bits {r tail : ℕ} (u b : Bool)
    (bounded : tail < r) (mark : b = true → tail = 0) :
    carry r (bits r u b tail) = bits r (u && b) (u ^^ b) tail := by
  cases u <;> cases b <;> simp [bits] at * <;> unfold carry <;> split_ifs <;> omega

theorem borrow_bits {r tail : ℕ} (u b : Bool)
    (bounded : tail < r) (mark : b = false → tail + 1 = r) :
    borrow r (bits r u b tail) = bits r (u || b) (!(u ^^ b)) tail := by
  cases u <;> cases b <;> simp [bits] at * <;> unfold borrow <;> split_ifs <;> omega

theorem copyOne_bits {r tail : ℕ} (b : Bool) (bounded : tail < r) :
    copyOne r (bits r true b tail) = bits r b true tail := by
  cases b <;> simp [bits] at * <;> unfold copyOne <;> split_ifs <;> omega

def setOdd (x : ℤ) : ℤ := x - x % 2 + 1

def setEven (x : ℤ) : ℤ := x - x % 2

theorem round_up_even (x : ℤ) : setOdd (x + 1) - 1 = x + x % 2 := by
  unfold setOdd
  omega

theorem round_down_odd (x : ℤ) : setEven (x - 1) + 1 = x - (1 - x % 2) := by
  unfold setEven
  omega

theorem round_up_even_idem (x : ℤ) :
    setOdd (setOdd (x + 1) - 1 + 1) - 1 = setOdd (x + 1) - 1 := by
  unfold setOdd
  omega

theorem round_down_odd_idem (x : ℤ) :
    setEven (setEven (x - 1) + 1 - 1) + 1 = setEven (x - 1) + 1 := by
  unfold setEven
  omega

end PEqualNP.Research.PeriodicBinaryCarry

#print axioms PEqualNP.Research.PeriodicBinaryCarry.carry_mono
#print axioms PEqualNP.Research.PeriodicBinaryCarry.borrow_mono
#print axioms PEqualNP.Research.PeriodicBinaryCarry.copyOne_mono
#print axioms PEqualNP.Research.PeriodicBinaryCarry.carry_bits
#print axioms PEqualNP.Research.PeriodicBinaryCarry.borrow_bits
#print axioms PEqualNP.Research.PeriodicBinaryCarry.copyOne_bits
#print axioms PEqualNP.Research.PeriodicBinaryCarry.round_up_even
#print axioms PEqualNP.Research.PeriodicBinaryCarry.round_down_odd
#print axioms PEqualNP.Research.PeriodicBinaryCarry.round_up_even_idem
#print axioms PEqualNP.Research.PeriodicBinaryCarry.round_down_odd_idem
