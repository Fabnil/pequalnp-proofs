import Mathlib

namespace PEqualNP.Research.QuadraticOrderedBlock

/-- A fixed high prefix ends just above one active state bit of weight d. -/
def upBlock (d : ℕ) (above : Bool) (x : ℕ) : ℕ :=
  if x < d then (if above then d else 0) else x

def downBlock (d cutoff x : ℕ) : ℕ :=
  if x < d then 0 else if x - d < cutoff then x - d else x

/-- The upward operation is ordered even on invalid thermometer codes. -/
theorem upBlock_mono (d : ℕ) (above : Bool) : Monotone (upBlock d above) := by
  intro x y order
  unfold upBlock
  split_ifs <;> omega

/-- The downward operation is ordered even on invalid thermometer codes. -/
theorem downBlock_mono (d cutoff : ℕ) : Monotone (downBlock d cutoff) := by
  intro x y order
  unfold downBlock
  split_ifs <;> omega

theorem upBlock_lt {d x : ℕ} (above : Bool) (bound : x < 2 * d) :
    upBlock d above x < 2 * d := by
  unfold upBlock
  split_ifs <;> omega

theorem downBlock_lt {d cutoff x : ℕ} (bound : x < 2 * d) :
    downBlock d cutoff x < 2 * d := by
  unfold downBlock
  split_ifs <;> omega

end PEqualNP.Research.QuadraticOrderedBlock

#print axioms PEqualNP.Research.QuadraticOrderedBlock.upBlock_mono
#print axioms PEqualNP.Research.QuadraticOrderedBlock.downBlock_mono
#print axioms PEqualNP.Research.QuadraticOrderedBlock.upBlock_lt
#print axioms PEqualNP.Research.QuadraticOrderedBlock.downBlock_lt
