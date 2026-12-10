import Mathlib

namespace PEqualNP.Research.QuarticPreparedArithmetic

/-- Left shift with an adjacent replacement bit before the shift. The two
arguments of the saturated branch represent an even half-width and its top. -/
def preparedLeft (halfBits : ℕ) (direction : Bool) (x : ℕ) : ℕ :=
  if x < 2 * 2 ^ halfBits then
    4 * (x / 2) + 2 * (((x / 2).testBit 1) ^^ direction).toNat
  else
    4 * 2 ^ halfBits - 1

/-- Right shift above the low two slots, setting a disposable carry guard. -/
def preparedRight (commit direction : Bool) (x : ℕ) : ℕ :=
  4 * (x / 8) + 2 * (commit && (((x / 8).testBit 0) ^^ direction)).toNat

private theorem bit_le_one (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

private theorem leftLow_ordered (direction : Bool) :
    Monotone (fun x : ℕ => 4 * (x / 2) + 2 * (((x / 2).testBit 1) ^^ direction).toNat) := by
  intro x y ordered
  have comparison : x / 2 ≤ y / 2 := Nat.div_le_div_right ordered
  rcases comparison.eq_or_lt with same | smaller
  · simp only [same, le_refl]
  · have bounded := bit_le_one (((x / 2).testBit 1) ^^ direction)
    change 4 * (x / 2) + 2 * (((x / 2).testBit 1) ^^ direction).toNat ≤
      4 * (y / 2) + 2 * (((y / 2).testBit 1) ^^ direction).toNat
    omega

private theorem leftLow_le_top (halfBits : ℕ) (direction : Bool) {x : ℕ}
    (inside : x < 2 * 2 ^ halfBits) :
    4 * (x / 2) + 2 * (((x / 2).testBit 1) ^^ direction).toNat ≤ 4 * 2 ^ halfBits - 1 := by
  have bounded := bit_le_one (((x / 2).testBit 1) ^^ direction)
  omega

theorem preparedLeft_mono (halfBits : ℕ) (direction : Bool) :
    Monotone (preparedLeft halfBits direction) := by
  intro x y ordered
  by_cases yLow : y < 2 * 2 ^ halfBits
  · rw [preparedLeft, preparedLeft, ite_eq_left (ordered.trans_lt yLow), ite_eq_left yLow]
    exact leftLow_ordered direction ordered
  · rw [preparedLeft, preparedLeft, ite_eq_right yLow]
    by_cases xLow : x < 2 * 2 ^ halfBits
    · rw [ite_eq_left xLow]
      exact leftLow_le_top halfBits direction xLow
    · rw [ite_eq_right xLow]

theorem preparedRight_mono (commit direction : Bool) :
    Monotone (preparedRight commit direction) := by
  intro x y ordered
  have comparison : x / 8 ≤ y / 8 := Nat.div_le_div_right ordered
  unfold preparedRight
  rcases comparison.eq_or_lt with same | smaller
  · simp only [same, le_refl]
  · have bounded := bit_le_one (commit && (((x / 8).testBit 0) ^^ direction))
    omega

theorem preparedRight_upper (commit direction : Bool) (x : ℕ) :
    preparedRight commit direction x / 4 = x / 8 := by
  have bounded := bit_le_one (commit && (((x / 8).testBit 0) ^^ direction))
  unfold preparedRight
  omega

def incrementLevel (work : ℕ) (marker commit direction : Bool) : ℕ :=
  let carry := marker ^^ direction
  4 * work + 2 * marker.toNat + (commit && carry).toNat + carry.toNat

theorem incrementLevel_work (work : ℕ) (marker commit direction : Bool) :
    incrementLevel work marker commit direction / 4 =
      work + (commit && !direction && marker).toNat := by
  cases marker <;> cases commit <;> cases direction <;>
    simp [incrementLevel, Bool.toNat] <;> omega

theorem incrementLevel_marker (work : ℕ) (marker commit direction : Bool) :
    (incrementLevel work marker commit direction / 2) % 2 =
      (if commit then direction else marker).toNat := by
  cases marker <;> cases commit <;> cases direction <;>
    simp [incrementLevel, Bool.toNat] <;> omega

end PEqualNP.Research.QuarticPreparedArithmetic

#print axioms PEqualNP.Research.QuarticPreparedArithmetic.preparedLeft_mono
#print axioms PEqualNP.Research.QuarticPreparedArithmetic.preparedRight_mono
#print axioms PEqualNP.Research.QuarticPreparedArithmetic.preparedRight_upper
#print axioms PEqualNP.Research.QuarticPreparedArithmetic.incrementLevel_work
#print axioms PEqualNP.Research.QuarticPreparedArithmetic.incrementLevel_marker

