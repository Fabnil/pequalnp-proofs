import Mathlib

namespace PEqualNP.Research.ParityRoundingWord

def upEven (x : ℤ) : ℤ := x + x % 2

def downEven (x : ℤ) : ℤ := x - x % 2

theorem upEven_mono : Monotone upEven := by
  intro x y xy
  rcases lt_or_eq_of_le xy with h | rfl
  · unfold upEven
    omega
  · exact le_rfl

theorem downEven_mono : Monotone downEven := by
  intro x y xy
  rcases lt_or_eq_of_le xy with h | rfl
  · unfold downEven
    omega
  · exact le_rfl

theorem write_parity_up (s r : ℤ) :
    upEven (upEven (2 * s + r) - r) = 2 * s + 2 * (r % 2) := by
  unfold upEven
  omega

theorem write_parity_down (s r : ℤ) :
    downEven (downEven (2 * s - r) + r) = 2 * s - 2 * (r % 2) := by
  unfold downEven
  omega

end PEqualNP.Research.ParityRoundingWord

#print axioms PEqualNP.Research.ParityRoundingWord.write_parity_up
#print axioms PEqualNP.Research.ParityRoundingWord.write_parity_down
#print axioms PEqualNP.Research.ParityRoundingWord.upEven_mono
#print axioms PEqualNP.Research.ParityRoundingWord.downEven_mono
