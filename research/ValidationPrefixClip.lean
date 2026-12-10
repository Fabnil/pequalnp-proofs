import Mathlib

namespace PEqualNP.Research.ValidationPrefixClip

/-- Keep the work and marker, and duplicate the marker into the low scratch. -/
def normalize (x : ℕ) : ℕ := 2 * (x / 2) + (x / 2) % 2

theorem normalize_mono : Monotone normalize := by
  intro x y ordered
  have comparison : x / 2 ≤ y / 2 := Nat.div_le_div_right ordered
  rcases comparison.eq_or_lt with same | smaller
  · simp only [normalize, same, le_refl]
  · unfold normalize
    omega

private theorem normalize_lt {x w : ℕ} (inside : x < 4 * w) : normalize x < 4 * w := by
  unfold normalize
  omega

/-- Shift the high prefix right without wrapping its low field.
An odd removed bit saturates the low field. -/
def lowField (bits x : ℕ) : ℕ :=
  let width := 4 * 2 ^ bits
  if (x / width) % 2 = 0 then normalize (x % width) else width - 1

def clip (bits x : ℕ) : ℕ :=
  let width := 4 * 2 ^ bits
  width * (x / width / 2) + lowField bits x

private theorem lowField_lt (bits x : ℕ) : lowField bits x < 4 * 2 ^ bits := by
  have positive : 0 < 2 ^ bits := by positivity
  change (if x / (4 * 2 ^ bits) % 2 = 0 then normalize (x % (4 * 2 ^ bits))
    else 4 * 2 ^ bits - 1) < 4 * 2 ^ bits
  split
  · exact normalize_lt (Nat.mod_lt _ (by positivity))
  · omega

theorem clip_mono (bits : ℕ) : Monotone (clip bits) := by
  intro x y ordered
  let width := 4 * 2 ^ bits
  have hi : x / width ≤ y / width := Nat.div_le_div_right ordered
  have groups : x / width / 2 ≤ y / width / 2 := Nat.div_le_div_right hi
  change width * (x / width / 2) + lowField bits x ≤
    width * (y / width / 2) + lowField bits y
  have xBound : lowField bits x < width := lowField_lt bits x
  rcases groups.eq_or_lt with sameGroup | earlierGroup
  · rw [sameGroup]
    apply Nat.add_le_add_left
    rcases hi.eq_or_lt with sameHigh | earlierHigh
    · have xSplit := Nat.mod_add_div x width
      have ySplit := Nat.mod_add_div y width
      have lowLe : x % width ≤ y % width := by rw [sameHigh] at xSplit; omega
      change (if x / width % 2 = 0 then normalize (x % width) else width - 1) ≤
        (if y / width % 2 = 0 then normalize (y % width) else width - 1)
      rw [sameHigh]
      split
      · exact normalize_mono lowLe
      · exact le_rfl
    · have odd : (y / width) % 2 ≠ 0 := by omega
      have atTop : lowField bits y = width - 1 := by
        unfold lowField
        exact ite_eq_right odd
      omega
  · have separated := Nat.mul_le_mul_left width (Nat.succ_le_of_lt earlierGroup)
    rw [Nat.mul_succ] at separated
    omega

theorem clip_high (bits x : ℕ) :
    clip bits x / (4 * 2 ^ bits) = x / (4 * 2 ^ bits) / 2 := by
  have positive : 0 < 4 * 2 ^ bits := by positivity
  unfold clip
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ positive]
  rw [Nat.div_eq_of_lt (lowField_lt bits x), Nat.zero_add]

theorem clip_on_low {bits x : ℕ} (inside : x < 4 * 2 ^ bits) :
    clip bits x = normalize x := by
  simp [clip, lowField, Nat.div_eq_of_lt inside, Nat.mod_eq_of_lt inside]

end PEqualNP.Research.ValidationPrefixClip

#print axioms PEqualNP.Research.ValidationPrefixClip.clip_mono
#print axioms PEqualNP.Research.ValidationPrefixClip.clip_high
#print axioms PEqualNP.Research.ValidationPrefixClip.clip_on_low

