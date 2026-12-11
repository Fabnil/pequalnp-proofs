import Mathlib

open scoped RealInnerProductSpace

namespace GaussianProjectionTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inward_margin {x y : E}
    (hx : |‖x‖ ^ 2 - 1| ≤ 1 / 16) (hy : |‖y‖ ^ 2 - 1| ≤ 1 / 16)
    (hxy : 15 / 8 ≤ ‖x - y‖ ^ 2) :
    ‖x‖ * ‖x - y‖ / 2 ≤ ⟪x, x - y⟫ := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hnorm := norm_sub_sq_real x y
  have hxlo := (abs_le.mp hx).1
  have hyhi := (abs_le.mp hy).2
  have hxhi := (abs_le.mp hx).2
  nlinarith only [hnorm, hxlo, hxhi, hyhi, hxy, sq_nonneg (‖x‖ - ‖x - y‖)]

theorem off_diagonal_after_noise {r s δ : ℝ} (hδ : δ ≤ 1)
    (h : r - s ≤ δ) :
    (1 - δ) * r ≤ (1 - δ) * s + δ := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hδ), sq_nonneg δ]

theorem dot_error {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : E} {x y : F} {ε : ℝ} (he : 0 ≤ ε)
    (huv : ‖u‖ ≤ 2 * ‖v‖) (hvu : ‖v‖ ≤ 2 * ‖u‖)
    (hx : |‖x‖ ^ 2 - ‖u‖ ^ 2| ≤ ε * ‖u‖ ^ 2)
    (hy : |‖y‖ ^ 2 - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2)
    (hxy : |‖x + y‖ ^ 2 - ‖u + v‖ ^ 2| ≤ ε * ‖u + v‖ ^ 2) :
    |⟪x, y⟫ - ⟪u, v⟫| ≤ 6 * ε * (‖u‖ * ‖v‖) := by
  have hbalance : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 4 * (‖u‖ * ‖v‖) := by
    nlinarith only [mul_le_mul_of_nonneg_left huv (norm_nonneg u),
      mul_le_mul_of_nonneg_left hvu (norm_nonneg v)]
  have hadd : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
    nlinarith only [h, sq_nonneg (‖u‖ - ‖v‖)]
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  obtain ⟨hxyl, hxyu⟩ := abs_le.mp hxy
  apply abs_le.mpr
  constructor <;> nlinarith only [hxl, hxu, hyl, hyu, hxyl, hxyu,
    norm_add_sq_real x y, norm_add_sq_real u v,
    mul_le_mul_of_nonneg_left hadd he, mul_le_mul_of_nonneg_left hbalance he]

theorem normalized_error {p q a b ε : ℝ} (hp : 0 < p) (he₀ : 0 ≤ ε)
    (he : ε ≤ 1 / 8) (hl : (1 - ε) * p ≤ q) (hu : q ≤ (1 + ε) * p)
    (hb : |b| ≤ p) (hab : |a - b| ≤ 6 * ε * p) :
    |a / q - b / p| ≤ 8 * ε := by
  have hq : 0 < q := (mul_pos (by linarith) hp).trans_le hl
  have hprod : |p - q| ≤ ε * p := abs_le.mpr ⟨by linarith, by linarith⟩
  let c : ℝ := b / p
  have hc : |c| ≤ 1 := by
    change |b / p| ≤ 1
    rwa [abs_div, abs_of_pos hp, div_le_one hp]
  have hcp : c * p = b := div_mul_cancel₀ _ hp.ne'
  change |a / q - c| ≤ 8 * ε
  calc
    |a / q - c| = |a - b + c * (p - q)| / q := by
      have h : a / q - c = (a - b + c * (p - q)) / q := by
        apply (eq_div_iff hq.ne').mpr
        rw [sub_mul, div_mul_cancel₀ _ hq.ne']
        linarith only [hcp]
      rw [h, abs_div, abs_of_pos hq]
    _ ≤ (7 * ε * p) / q := by
      have herr : |c * (p - q)| ≤ ε * p := by
        rw [abs_mul]
        exact (mul_le_mul hc hprod (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      apply div_le_div_of_nonneg_right _ hq.le
      exact (abs_add_le _ _).trans (by linarith)
    _ ≤ 8 * ε := by
      apply (div_le_iff₀ hq).mpr
      calc
        7 * ε * p ≤ (8 * ε) * ((1 - ε) * p) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hp.le
          nlinarith only [mul_nonneg he₀ (show 0 ≤ 1 - 8 * ε by linarith)]
        _ ≤ (8 * ε) * q := mul_le_mul_of_nonneg_left hl (by positivity)

theorem covariance_error {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : E} {x y : F} {ε : ℝ} (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 8)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (huv : ‖u‖ ≤ 2 * ‖v‖) (hvu : ‖v‖ ≤ 2 * ‖u‖)
    (hx : |‖x‖ ^ 2 - ‖u‖ ^ 2| ≤ ε * ‖u‖ ^ 2)
    (hy : |‖y‖ ^ 2 - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2)
    (hxy : |‖x + y‖ ^ 2 - ‖u + v‖ ^ 2| ≤ ε * ‖u + v‖ ^ 2) :
    |⟪x, y⟫ / (‖x‖ * ‖y‖) - ⟪u, v⟫ / (‖u‖ * ‖v‖)| ≤ 8 * ε := by
  have hε : 0 ≤ 1 - ε := by linarith
  have hxl : (1 - ε) * ‖u‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith only [(abs_le.mp hx).1]
  have hyl : (1 - ε) * ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith only [(abs_le.mp hy).1]
  have hxu : ‖x‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 := by linarith only [(abs_le.mp hx).2]
  have hyu : ‖y‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2 := by linarith only [(abs_le.mp hy).2]
  refine normalized_error (mul_pos hu hv) he₀ he ?_ ?_ (abs_real_inner_le_norm _ _)
    (dot_error he₀ huv hvu hx hy hxy)
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((1 - ε) * (‖u‖ * ‖v‖)) ^ 2 =
          ((1 - ε) * ‖u‖ ^ 2) * ((1 - ε) * ‖v‖ ^ 2) := by ring
      _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_le_mul hxl hyl (by positivity) (by positivity)
      _ = (‖x‖ * ‖y‖) ^ 2 := by ring
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ ≤ ((1 + ε) * ‖u‖ ^ 2) * ((1 + ε) * ‖v‖ ^ 2) :=
        mul_le_mul hxu hyu (by positivity) (by positivity)
      _ = ((1 + ε) * (‖u‖ * ‖v‖)) ^ 2 := by ring

theorem coloring_exponent_slack :
    (1 - (692601 : ℚ) / 1000000) / 2 + 1 / 10000000 < 1537 / 10000 := by
  norm_num

end GaussianProjectionTransfer
