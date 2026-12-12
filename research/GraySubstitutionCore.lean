import Mathlib

namespace PEqualNP.Research.GraySubstitutionCore

def band (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 1

private theorem bit_cases (x : ℤ) (hx : band x) : x = 0 ∨ x = 1 := by
  unfold band at hx
  omega

/-- The two inner heights are the forward height and the height read at
the reflected address. A negative outer step reverses and negates the word. -/
def spliceHeight (p next q reflected innerNet : ℤ) : ℤ :=
  if p < next then p * innerNet + q
  else if next < p then p * innerNet + reflected - innerNet
  else p * innerNet

theorem splice_height_band (p next q reflected innerNet : ℤ)
    (hp : band p) (hn : band next) (hq : band q) (hr : band reflected)
    (hi : band innerNet) : band (spliceHeight p next q reflected innerNet) := by
  rcases bit_cases p hp with rfl | rfl <;> rcases bit_cases next hn with rfl | rfl
  · simp [spliceHeight, band]
  · simpa [spliceHeight] using hq
  · simpa [spliceHeight] using hr
  · simpa [spliceHeight] using hi

theorem splice_height_start (p next innerNet : ℤ) :
    spliceHeight p next 0 innerNet innerNet = p * innerNet := by
  unfold spliceHeight
  split_ifs <;> ring

theorem splice_height_finish (p next innerNet : ℤ) (hp : band p) (hn : band next) :
    spliceHeight p next innerNet 0 innerNet = next * innerNet := by
  rcases bit_cases p hp with rfl | rfl <;>
    rcases bit_cases next hn with rfl | rfl <;> simp [spliceHeight]

theorem complement_height_band (y : ℤ) (hy : band y) : band (1 - y) := by
  unfold band at *
  omega

end PEqualNP.Research.GraySubstitutionCore

#print axioms PEqualNP.Research.GraySubstitutionCore.splice_height_band
#print axioms PEqualNP.Research.GraySubstitutionCore.splice_height_start
#print axioms PEqualNP.Research.GraySubstitutionCore.splice_height_finish
#print axioms PEqualNP.Research.GraySubstitutionCore.complement_height_band
