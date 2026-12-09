import Mathlib

namespace PEqualNP.Research.OrderedScratchBlock

/-- Local numeric value for two leading bits followed by a tail below r. -/
def encode (r : ℕ) (u b : Bool) (tail : ℕ) : ℕ :=
  2 * r * u.toNat + r * b.toNat + tail

def propagate (r x : ℕ) : ℕ :=
  if x < r then x else
    if x < 2 * r then r - 1 else
      if x < 3 * r then x - r else 4 * r - 1

def emit (r x : ℕ) : ℕ :=
  if x < r then x else
    if x < 2 * r then 2 * r else
      if x < 3 * r then x else 4 * r - 1

def clearMarker (r x : ℕ) : ℕ :=
  if x < r then x else r - 1

def copyUp (r x : ℕ) : ℕ :=
  if x < r then x else if x < 2 * r then x + r else 3 * r

theorem propagate_mono (r : ℕ) : Monotone (propagate r) := by
  intro x y h
  unfold propagate
  split_ifs <;> omega

theorem emit_mono (r : ℕ) : Monotone (emit r) := by
  intro x y h
  unfold emit
  split_ifs <;> omega

theorem clearMarker_mono (r : ℕ) : Monotone (clearMarker r) := by
  intro x y h
  unfold clearMarker
  split_ifs <;> omega

theorem copyUp_mono (r : ℕ) : Monotone (copyUp r) := by
  intro x y h
  unfold copyUp
  split_ifs <;> omega

/-- Move the marker up past a data bit, without changing the saved tail. -/
theorem propagate_encode {r tail : ℕ} (u b : Bool)
    (bounded : tail < r) (marked : b = true → tail + 1 = r) :
    propagate r (encode r u b tail) = encode r (u && b) u tail := by
  cases u <;> cases b <;> simp [encode, propagate] at * <;> split_ifs <;> omega

/-- Only a marked zero moves up. Its saved tail is reset. -/
theorem emit_encode {r tail : ℕ} (u b : Bool)
    (bounded : tail < r) (marked : b = true → tail + 1 = r) :
    emit r (encode r u b tail) = encode r (u || b) (u && b)
      (if b && !u then 0 else tail) := by
  cases u <;> cases b <;> simp [encode] at * <;> unfold emit <;> split_ifs <;> omega

theorem clearMarker_encode {r tail : ℕ} (b : Bool)
    (bounded : tail < r) (marked : b = true → tail + 1 = r) :
    clearMarker r (r * b.toNat + tail) = tail := by
  cases b <;> simp at * <;> unfold clearMarker <;> split_ifs <;> omega

theorem copyUp_encode {r tail : ℕ} (b : Bool) (bounded : tail < r) :
    copyUp r (encode r false b tail) = encode r b false tail := by
  cases b <;> simp [encode, copyUp] at * <;> split_ifs <;> omega

end PEqualNP.Research.OrderedScratchBlock

#print axioms PEqualNP.Research.OrderedScratchBlock.propagate_mono
#print axioms PEqualNP.Research.OrderedScratchBlock.emit_mono
#print axioms PEqualNP.Research.OrderedScratchBlock.clearMarker_mono
#print axioms PEqualNP.Research.OrderedScratchBlock.copyUp_mono
#print axioms PEqualNP.Research.OrderedScratchBlock.propagate_encode
#print axioms PEqualNP.Research.OrderedScratchBlock.emit_encode
#print axioms PEqualNP.Research.OrderedScratchBlock.clearMarker_encode
#print axioms PEqualNP.Research.OrderedScratchBlock.copyUp_encode
