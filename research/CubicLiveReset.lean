import Mathlib

namespace PEqualNP.Research.CubicLiveReset

def wordStep (M V : ℕ) : ℕ := if 2 * M ≤ V then V - M else V / 2

theorem low_closed (M V : ℕ) (h : V < 2*M) : wordStep M V < 2*M := by
  simp [wordStep, not_le.mpr h]
  omega

theorem word_two_steps_low (M V : ℕ) (h : V < 4*M) :
    wordStep M (wordStep M V) < 2*M := by
  unfold wordStep
  split_ifs <;> omega

theorem reflected_left_resets (N X y : ℕ) (hy : y ≤ 1) (half : 2*X + 2 ≤ N) :
    2*X + y - N = 0 := by omega

theorem reflection_formula (N X y : ℕ) (hX : X < N) (hy : y ≤ 1) :
    N - 1 - min (2*(N-1-X)+(1-y)) (N-1) = 2*X+y-N := by
  omega

def lateCarry (sign a b : Bool) : Bool := if sign then a && b else a || b

def lateTail (half : ℕ) (sign a b : Bool) (tail : ℕ) : ℕ :=
  half * (a ^^ b ^^ (!sign)).toNat +
    if sign == b then tail / 2 else if sign then half - 1 else 0

theorem positive_growth_last_two (half tail : ℕ) (old : Bool) :
    let afterB := lateCarry false true old
    let afterT := lateTail half false true old tail
    lateCarry false false afterB = true ∧ lateTail half false false afterB afterT = 0 := by
  cases old <;> simp [lateCarry, lateTail]

theorem negative_growth_last_with_zero (half tail : ℕ) (hp : 0 < half) :
    lateCarry true true false = false ∧ lateTail half true true false tail = 2*half - 1 := by
  simp [lateCarry, lateTail]
  omega

theorem negative_growth_last_with_one (half tail : ℕ) (ht : tail < 2*half) :
    lateCarry true false true = false ∧
    half ≤ lateTail half true false true tail ∧ lateTail half true false true tail < 2*half := by
  simp [lateCarry, lateTail]
  omega

def padBit (carry mode mismatch : Bool) : Bool := if mismatch then mode else carry

theorem forced_start_carry (carry : Bool) : padBit (padBit carry true true) true false = true := by
  rfl

theorem dummy_finishes_live_code (m offset : ℕ) (even : offset % 2 = 0) :
    m + (offset + 2) / 2 = m + offset / 2 + 1 := by omega

end PEqualNP.Research.CubicLiveReset

#print axioms PEqualNP.Research.CubicLiveReset.low_closed
#print axioms PEqualNP.Research.CubicLiveReset.word_two_steps_low
#print axioms PEqualNP.Research.CubicLiveReset.reflected_left_resets
#print axioms PEqualNP.Research.CubicLiveReset.reflection_formula
#print axioms PEqualNP.Research.CubicLiveReset.positive_growth_last_two
#print axioms PEqualNP.Research.CubicLiveReset.negative_growth_last_with_zero
#print axioms PEqualNP.Research.CubicLiveReset.negative_growth_last_with_one
#print axioms PEqualNP.Research.CubicLiveReset.forced_start_carry
#print axioms PEqualNP.Research.CubicLiveReset.dummy_finishes_live_code
