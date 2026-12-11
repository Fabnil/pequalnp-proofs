import Mathlib

namespace PEqualNP.Research.OrderedRadixBand

/-- A threshold on one radix band reduces to its required incoming digit and remainder. -/
theorem radixThreshold (base old divisor digit threshold : ℕ)
    (basePos : 0 < base) (divisorPos : 0 < divisor) (oldFits : old < base) :
    threshold ≤ (old + digit * base) / divisor ↔
      threshold * divisor / base < digit ∨
        digit = threshold * divisor / base ∧ threshold * divisor % base ≤ old := by
  rw [Nat.le_div_iff_mul_le divisorPos]
  set q := threshold * divisor / base
  set v := threshold * divisor % base
  have hSplit : q * base + v = threshold * divisor := Nat.div_add_mod' _ _
  have hFit : v < base := Nat.mod_lt _ basePos
  rw [← hSplit]
  by_cases hHigh : q < digit
  · have hMul : (q + 1) * base ≤ digit * base :=
      Nat.mul_le_mul_right base (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hMul
    simp only [hHigh, true_or, iff_true]
    omega
  · by_cases hSame : digit = q
    · subst digit
      simp only [lt_self_iff_false, false_or, true_and]
      omega
    · have hMul : (digit + 1) * base ≤ q * base :=
        Nat.mul_le_mul_right base (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hMul
      simp only [hHigh, hSame, false_and, or_self, iff_false]
      omega

/-- Taking an ordinate digit commutes with division by any positive integer. -/
theorem divisionDigit (x divisor place : ℕ) :
    (x / divisor / 2 ^ place) % 2 = (x / 2 ^ place / divisor) % 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm divisor]

theorem thirdQuotientLastBit (higher bit : ℕ) (hbit : bit ≤ 1) :
    ((2 * higher + bit) / 3) % 2 =
      if higher % 3 = 2 then 1 else if higher % 3 = 1 then bit else 0 := by
  have divide : (2 * higher + bit) / 3 =
      2 * (higher / 3) + (2 * (higher % 3) + bit) / 3 := by omega
  rw [divide]
  split
  · omega
  · split <;> omega

/-- The place-j bit of floor(x/3) reads its own bit and the ternary residue of its prefix. -/
theorem thirdQuotientDigit (x place : ℕ) :
    (x / 3 / 2 ^ place) % 2 =
      if (x / 2 ^ (place + 1)) % 3 = 2 then 1
      else if (x / 2 ^ (place + 1)) % 3 = 1 then (x / 2 ^ place) % 2
      else 0 := by
  rw [divisionDigit]
  set word := x / 2 ^ place
  have splitWord : 2 * (word / 2) + word % 2 = word := Nat.div_add_mod _ _
  have hPrefix : word / 2 = x / 2 ^ (place + 1) := by
    dsimp [word]
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have result := thirdQuotientLastBit (word / 2) (word % 2) (by omega)
  rwa [splitWord, hPrefix] at result

theorem ternaryDigitPolynomial : ∀ (r : ZMod 3) (b : Bool),
    (if r = 2 then 1 else if r = 1 then (if b then 1 else 0) else 0) =
      1 - (r - 2) ^ 2 + (if b then 1 else 0) * (1 - (r - 1) ^ 2) := by
  decide

end PEqualNP.Research.OrderedRadixBand

#print axioms PEqualNP.Research.OrderedRadixBand.radixThreshold
#print axioms PEqualNP.Research.OrderedRadixBand.divisionDigit
#print axioms PEqualNP.Research.OrderedRadixBand.thirdQuotientDigit
#print axioms PEqualNP.Research.OrderedRadixBand.ternaryDigitPolynomial
