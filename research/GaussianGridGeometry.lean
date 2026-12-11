import Mathlib

/-!
# A one-sided rounding bound for Gaussian local maxima

The local-maximum cone of a unit vector relative to neighbours with nonpositive
inner products lies inside the preimage of its grid winning set after a fixed
translation. The Gaussian kernel also changes by bounded factors both under the
translation and within each grid cell.
-/

open scoped RealInnerProductSpace ENNReal
open MeasureTheory

namespace GaussianGridGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating the whole winning cone by `3 * ε` in the vertex's own unit
direction makes its lead exceed every possible loss from rounding by `ε`. -/
theorem rounded_strict_lead {g v w z : E} {ε : ℝ}
    (hε : 0 < ε) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ ≤ 0)
    (hwin : ⟪g, w⟫ ≤ ⟪g, v⟫)
    (hround : ‖z - (g + (3 * ε) • v)‖ ≤ ε) :
    ⟪z, w⟫ < ⟪z, v⟫ := by
  let err := z - (g + (3 * ε) • v)
  have hdecomp : z = (g + (3 * ε) • v) + err := by
    simp [err]
  have hnorm : ‖v - w‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [hv, hw])
  have hbound : 0 ≤ ‖v - w‖ := norm_nonneg _
  have herror : -(2 * ε) ≤ ⟪err, v - w⟫ := by
    apply neg_le_of_abs_le
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hround hnorm hbound hε.le).trans_eq (mul_comm _ _))
  rw [inner_sub_right] at herror
  have hself : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hscale : 0 ≤ (3 * ε) * (-⟪v, w⟫) :=
    mul_nonneg (by positivity) (neg_nonneg.mpr hvw)
  rw [hdecomp]
  simp only [inner_add_left, real_inner_smul_left, hself, mul_one]
  linarith

noncomputable def kernel (x : E) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2)

/-- Pointwise change of Gaussian density under translation inside radius `R`. -/
theorem kernel_shift_lower {x v : E} {s R : ℝ} (hv : ‖v‖ = 1)
    (hs : 0 ≤ s) (hx : ‖x‖ ≤ R) :
    Real.exp (-(s * R + s ^ 2 / 2)) * kernel x ≤ kernel (x + s • v) := by
  have htri : ‖x + s • v‖ ≤ ‖x‖ + s := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hv] using norm_add_le x (s • v)
  have hsq : ‖x + s • v‖ ^ 2 ≤ (‖x‖ + s) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri _
  have hprod : s * ‖x‖ ≤ s * R := mul_le_mul_of_nonneg_left hx hs
  unfold kernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- A grid cell of circumradius `ε` centred at a point of radius at most `R`
has a pointwise Gaussian density distortion bounded in both directions. -/
theorem kernel_cell_bounds {x center : E} {ε R : ℝ}
    (hε : 0 ≤ ε) (hround : ‖x - center‖ ≤ ε) (hc : ‖center‖ ≤ R) :
    Real.exp (-(ε * R + ε ^ 2 / 2)) * kernel center ≤ kernel x ∧
      kernel x ≤ Real.exp (ε * R + ε ^ 2 / 2) * kernel center := by
  have hd := (abs_norm_sub_norm_le x center).trans hround
  have hs : ‖x‖ + ‖center‖ ≤ 2 * R + ε := by
    have hsub := (abs_le.mp hd).2
    linarith
  have hp : |‖x‖ ^ 2 - ‖center‖ ^ 2| ≤ ε * (2 * R + ε) := by
    calc
      |‖x‖ ^ 2 - ‖center‖ ^ 2| = |‖x‖ - ‖center‖| * (‖x‖ + ‖center‖) := by
        rw [show ‖x‖ ^ 2 - ‖center‖ ^ 2 = (‖x‖ - ‖center‖) * (‖x‖ + ‖center‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ ε * (2 * R + ε) :=
        mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add]
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩

section Measure

variable [MeasurableSpace E] [BorelSpace E] [MeasurableAdd E]

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableAdd E] in
noncomputable def mass (μ : Measure E) (S : Set E) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal (kernel x) ∂μ

/-- A translated bounded region retains a controlled fraction of its Gaussian
mass. The kernel is unnormalised, so the statement applies to any consistent
normalisation of a translation-invariant base measure. -/
theorem mass_shift_lower (μ : Measure E) [μ.IsAddRightInvariant]
    {S : Set E} (hS : MeasurableSet S) {v : E} {s R : ℝ}
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) (hR : ∀ x ∈ S, ‖x‖ ≤ R) :
    ENNReal.ofReal (Real.exp (-(s * R + s ^ 2 / 2))) * mass μ S ≤
      mass μ ((fun x => x + s • v) '' S) := by
  let e := MeasurableEquiv.addRight (s • v)
  let T := e '' S
  have hT : MeasurableSet T := e.measurableEmbedding.measurableSet_image.mpr hS
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (kernel x)
  have hf : Measurable f := by
    dsimp [f, kernel]
    fun_prop
  let a := ENNReal.ofReal (Real.exp (-(s * R + s ^ 2 / 2)))
  have hmem (x : E) : x + s • v ∈ T ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, he⟩
      change y + s • v = x + s • v at he
      rwa [add_right_cancel he] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  change a * (∫⁻ x in S, f x ∂μ) ≤ ∫⁻ x in T, f x ∂μ
  rw [← lintegral_indicator hS, ← lintegral_indicator hT,
    ← lintegral_const_mul _ (hf.indicator hS)]
  calc
    (∫⁻ x, a * S.indicator f x ∂μ) ≤ ∫⁻ x, T.indicator f (x + s • v) ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx)]
        dsimp [a, f]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (kernel_shift_lower hv hs (hR x hx))
      · simp [Set.indicator_of_notMem hx]
    _ = ∫⁻ x, T.indicator f x ∂μ := lintegral_add_right_eq_self _ _

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableAdd E] in
theorem mass_cell_bounds (μ : Measure E) {C : Set E} (hC : MeasurableSet C)
    {center : E} {ε R : ℝ} (hε : 0 ≤ ε) (hcenter : ‖center‖ ≤ R)
    (hCdist : ∀ x ∈ C, ‖x - center‖ ≤ ε) :
    ENNReal.ofReal (Real.exp (-(ε * R + ε ^ 2 / 2)) * kernel center) * μ C ≤ mass μ C ∧
      mass μ C ≤ ENNReal.ofReal (Real.exp (ε * R + ε ^ 2 / 2) * kernel center) * μ C := by
  simp only [mass, ← setLIntegral_const]
  constructor <;> apply setLIntegral_mono' hC <;> intro x hx <;>
    apply ENNReal.ofReal_le_ofReal
  · exact (kernel_cell_bounds hε (hCdist x hx) hcenter).1
  · exact (kernel_cell_bounds hε (hCdist x hx) hcenter).2

/-- A finite-grid rounding map preserves a uniform, explicit fraction of the
Gaussian mass of each bounded local-maximum event. The same map may be used
for every neighbourhood, including neighbourhoods chosen in earlier rounds. -/
theorem rounded_win_mass_lower (μ : Measure E) [μ.IsAddRightInvariant]
    {S neighbours : Set E} (hS : MeasurableSet S)
    {v : E} {ε R : ℝ} (hε : 0 < ε) (hv : ‖v‖ = 1)
    (hN : ∀ w ∈ neighbours, ‖w‖ = 1 ∧ ⟪v, w⟫ ≤ 0)
    (hR : ∀ x ∈ S, ‖x‖ ≤ R)
    (hwin : ∀ x ∈ S, ∀ w ∈ neighbours, ⟪x, w⟫ ≤ ⟪x, v⟫)
    (round : E → E)
    (hround : ∀ x ∈ S, ‖round (x + (3 * ε) • v) - (x + (3 * ε) • v)‖ ≤ ε) :
    ENNReal.ofReal (Real.exp (-((3 * ε) * R + (3 * ε) ^ 2 / 2))) * mass μ S ≤
      mass μ {z | ∀ w ∈ neighbours, ⟪round z, w⟫ < ⟪round z, v⟫} := by
  apply (mass_shift_lower μ hS hv (show 0 ≤ 3 * ε by positivity) hR).trans
  apply lintegral_mono_set
  rintro z ⟨x, hx, rfl⟩ w hw
  exact rounded_strict_lead hε hv (hN w hw).1 (hN w hw).2 (hwin x hx w hw) (hround x hx)

end Measure

end GaussianGridGeometry
