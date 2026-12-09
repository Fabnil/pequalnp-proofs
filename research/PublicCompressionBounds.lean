import Mathlib

namespace PEqualNP.Research.PublicCompressionBounds

theorem third_bonferroni_pointwise (k : ℕ) :
    (1 : ℝ) - k + (k : ℝ) * (k - 1 : ℝ) / 2 -
      (k : ℝ) * (k - 1 : ℝ) * (k - 2 : ℝ) / 6
      ≤ if k = 0 then 1 else 0 := by
  by_cases hk : k < 3
  · interval_cases k <;> norm_num
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hk)
    have hz : k ≠ 0 := by omega
    simp [hz]
    have hp : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith only [hp]

theorem void_affine_bound (p load avoid : ℝ) (hp : 0 ≤ p) (_hl : 0 ≤ load)
    (ha : 0 ≤ avoid)
    (bonferroni : 1 - load + load ^ 2 / 2 - load ^ 3 / 6 -
      (p / 2 + p ^ 2 / 3) * load ≤ avoid) :
    11 / 12 - (5 / 8 + p / 2 + p ^ 2 / 3) * load ≤ avoid := by
  by_cases small : load ≤ 2
  · have ht := mul_nonneg (sq_nonneg (load - 1 / 2)) (sub_nonneg.mpr small)
    nlinarith only [ht, bonferroni]
  · have hlarge : 2 ≤ load := (le_of_not_ge small)
    have hextra : 0 ≤ (p / 2 + p ^ 2 / 3) * load := by positivity
    nlinarith only [ha, hlarge, hextra]

theorem average_void_bound (p load avoid : ℝ)
    (hp : 0 ≤ p) (hpMax : p ≤ 1 / 8) (hl : 0 ≤ load) (hlMax : load ≤ 1 / 2)
    (meanBound : 11 / 12 - (5 / 8 + p / 2 + p ^ 2 / 3) * load ≤ avoid) :
    73 / 128 ≤ avoid := by
  have hsq : p ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have hp' := mul_nonneg (sub_nonneg.mpr hpMax) (show 0 ≤ 1 / 8 + p by linarith)
    nlinarith only [hp']
  have hc : 5 / 8 + p / 2 + p ^ 2 / 3 ≤ (133 / 192 : ℝ) := by
    linarith only [hpMax, hsq]
  have hmul := mul_le_mul hc hlMax hl (show (0 : ℝ) ≤ 133 / 192 by norm_num)
  linarith only [meanBound, hmul]

end PEqualNP.Research.PublicCompressionBounds

#print axioms PEqualNP.Research.PublicCompressionBounds.third_bonferroni_pointwise
#print axioms PEqualNP.Research.PublicCompressionBounds.void_affine_bound
#print axioms PEqualNP.Research.PublicCompressionBounds.average_void_bound
