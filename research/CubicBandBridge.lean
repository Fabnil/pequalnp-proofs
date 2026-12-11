import Mathlib

namespace PEqualNP.Research.CubicBandBridge

def highBit (negative a b : Bool) : Bool := negative ^^ a ^^ b

def carry (negative a b : Bool) : Bool :=
  if negative then a || b else a && b

def tail (half : ℕ) (negative star a b : Bool) (t : ℕ) : ℕ :=
  let active := negative ^^ star
  half * (highBit negative a b).toNat +
    if b == active then t / 2 else if active then half - 1 else 0

def delimiter (negative star b : Bool) (t : ℕ) : ℕ :=
  let active := negative ^^ star
  if b == active then t % 2 else active.toNat

def localOutput (half : ℕ) (negative star a b : Bool) (t : ℕ) : ℕ :=
  2 * (2 * half * (carry negative a b).toNat + tail half negative star a b t) +
    delimiter negative star b t

theorem later_blocks_ordered (half : ℕ) (negative star a b c d : Bool) (x y : ℕ)
    (hx : x < 2 * half) (hy : y < 2 * half)
    (plane : 2 * a.toNat + b.toNat < 2 * c.toNat + d.toNat) :
    localOutput half negative star a b x ≤ localOutput half negative star c d y := by
  cases negative <;> cases star <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [localOutput, carry, tail, highBit, delimiter] at * <;> omega

theorem one_block_ordered (half : ℕ) (negative star a b : Bool) (x y : ℕ)
    (ordered : x ≤ y) :
    localOutput half negative star a b x ≤ localOutput half negative star a b y := by
  cases negative <;> cases star <;> cases a <;> cases b <;>
    simp [localOutput, carry, tail, highBit, delimiter] <;> omega

theorem bridge_negative_frame (half t : ℕ) :
    2 * half * (carry false true true).toNat + tail half false true true true t =
      2 * half + t / 2 := by
  simp [carry, tail, highBit]

theorem bridge_positive_frame (half t : ℕ) :
    2 * half * (carry true true false).toNat + tail half true true true false t =
      2 * half + t / 2 := by
  simp [carry, tail, highBit]

theorem even_round_bridge (m w move : ℕ)
    (even : w % 2 = 0) (bit : move ≤ 1) (fit : move ≤ w) :
    2 * (m + (w - move) / 2) = 2 * m + w - 2 * move := by
  omega

theorem alternating_positive_code (m offset u move : ℕ)
    (even : offset % 2 = 0) (bit : move ≤ 1) :
    2 * (m + (offset + 2*u + 1 + move) / 2) =
      2*m + offset + 2*(u + move) := by
  omega

theorem alternating_negative_code (m u move : ℕ)
    (bit : move ≤ 1) (fit : move ≤ u) :
    2 * (m + (2*u - move) / 2) + 1 = 2*m + 2*(u - move) + 1 := by
  omega

/-- A lower-half step followed by its opposite on the same half
only moves the point crossing the comparison threshold. -/
theorem selective_lower_pair (threshold u : ℕ) :
    (let v := if u < threshold then u + 1 else u
     if v < threshold then v - 1 else v) =
      if u + 1 = threshold then u + 1 else u := by
  dsimp only
  split_ifs <;> omega

theorem selective_upper_pair (threshold u : ℕ) (positive : 0 < threshold) :
    (let v := if threshold ≤ u then u - 1 else u
     if threshold ≤ v then v + 1 else v) =
      if u = threshold then u - 1 else u := by
  dsimp only
  split_ifs <;> omega

end PEqualNP.Research.CubicBandBridge

#print axioms PEqualNP.Research.CubicBandBridge.later_blocks_ordered
#print axioms PEqualNP.Research.CubicBandBridge.one_block_ordered
#print axioms PEqualNP.Research.CubicBandBridge.bridge_negative_frame
#print axioms PEqualNP.Research.CubicBandBridge.bridge_positive_frame
#print axioms PEqualNP.Research.CubicBandBridge.even_round_bridge
#print axioms PEqualNP.Research.CubicBandBridge.alternating_positive_code
#print axioms PEqualNP.Research.CubicBandBridge.alternating_negative_code
#print axioms PEqualNP.Research.CubicBandBridge.selective_lower_pair
#print axioms PEqualNP.Research.CubicBandBridge.selective_upper_pair
