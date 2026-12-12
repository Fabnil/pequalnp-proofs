import Mathlib

namespace PEqualNP.Research.OrderedShiftSmallWidth

theorem suffix_parity (total : ℕ → ℤ)
    (unit : ∀ j, total (j + 1) = total j + 1 ∨ total (j + 1) = total j - 1)
    (start length : ℕ) :
    (total (start + length) - total start) % 2 = (length : ℤ) % 2 := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    rcases unit (start + length) with up | down
    · rw [up]
      omega
    · rw [down]
      omega

theorem odd_difference {difference : ℤ} (lower : 0 ≤ difference) (upper : difference ≤ 2)
    (odd : difference % 2 = 1) : difference = 1 := by omega

theorem even_difference {difference next : ℤ} (up : Bool)
    (lower : 0 ≤ difference) (upper : difference ≤ 2)
    (nextLower : 0 ≤ next) (nextUpper : next ≤ 2)
    (even : difference % 2 = 0)
    (transition : next = difference - (if up then 1 else -1)) :
    difference = if up then 2 else 0 := by
  cases up <;> simp_all <;> omega

end PEqualNP.Research.OrderedShiftSmallWidth

#print axioms PEqualNP.Research.OrderedShiftSmallWidth.suffix_parity
#print axioms PEqualNP.Research.OrderedShiftSmallWidth.odd_difference
#print axioms PEqualNP.Research.OrderedShiftSmallWidth.even_difference
