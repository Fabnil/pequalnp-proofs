import Mathlib

namespace StratifiedParityRepair

/-- An integral moment in a direction exposed only by the removed rows vanishes
when its fractional gauge bound on those rows is less than one. -/
theorem unsupported_shift_zero (z : ℤ) (gauge : ℝ) (rareRows : ℕ)
    (hg : |(z : ℝ)| ≤ gauge * rareRows) (hs : gauge * rareRows < 1) : z = 0 := by
  have habs : |(z : ℝ)| < 1 := hg.trans_lt hs
  rw [← Int.cast_abs] at habs
  have hz : |z| < (1 : ℤ) := by exact_mod_cast habs
  exact Int.abs_lt_one_iff.mp hz

/-- A core-neutral fractional representative provides signed flip probabilities
on either baseline label after the small gauge correction. -/
theorem neutral_mix_flip_probability (b : Bool) (a v u : ℝ)
    (ha : 0 ≤ a) (hv₀ : 1 / 4 ≤ v) (hv₁ : v ≤ 3 / 4)
    (hu : |u| ≤ a / 8) :
    let p := if b then a * (1 - v) - u else a * v + u
    a / 8 ≤ p ∧ p ≤ a := by
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  have hav₀ : a / 4 ≤ a * v := by nlinarith [mul_le_mul_of_nonneg_left hv₀ ha]
  have hav₁ : a * v ≤ 3 * a / 4 := by nlinarith [mul_le_mul_of_nonneg_left hv₁ ha]
  cases b
  · change a / 8 ≤ a * v + u ∧ a * v + u ≤ a
    constructor <;> linarith
  · change a / 8 ≤ a * (1 - v) - u ∧ a * (1 - v) - u ≤ a
    rw [mul_sub, mul_one]
    constructor <;> linarith

end StratifiedParityRepair
