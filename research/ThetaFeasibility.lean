import Mathlib

namespace ThetaFeasibility

/-- The arrowhead Gram matrix with top entry 1, all anchor correlations
`eta`, and remaining block `eta I` has a coercivity margin `eta / 2`.
This is the quadratic form of an interior point for the witness SDPs. -/
theorem arrowhead_lower (q : ℕ) (z : Fin q → ℝ) (a eta : ℝ)
    (heta : 0 ≤ eta) (heta_one : eta ≤ 1) (small : 4 * eta * q ≤ 1) :
    eta / 2 * (a ^ 2 + ∑ i, z i ^ 2) ≤
      a ^ 2 + 2 * eta * a * (∑ i, z i) + eta * ∑ i, z i ^ 2 := by
  let s := ∑ i, z i
  let u := ∑ i, z i ^ 2
  have hu : 0 ≤ u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cs : s ^ 2 ≤ (q : ℝ) * u := by
    simpa [s, u] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) z
  have hcross : - a ^ 2 / 2 - 2 * eta ^ 2 * s ^ 2 ≤ 2 * eta * a * s := by
    nlinarith [sq_nonneg (a + 2 * eta * s)]
  have hcoef : 2 * eta ^ 2 * q ≤ eta / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left small heta]
  have hquad : 2 * eta ^ 2 * s ^ 2 ≤ eta / 2 * u := by
    calc
      2 * eta ^ 2 * s ^ 2 ≤ 2 * eta ^ 2 * ((q : ℝ) * u) :=
        mul_le_mul_of_nonneg_left cs (by positivity)
      _ = (2 * eta ^ 2 * q) * u := by ring
      _ ≤ eta / 2 * u := mul_le_mul_of_nonneg_right hcoef hu
  have hhead : eta * a ^ 2 ≤ a ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right heta_one (sq_nonneg a)
  change eta / 2 * (a ^ 2 + u) ≤ a ^ 2 + 2 * eta * a * s + eta * u
  nlinarith

noncomputable def gramEntry (q : ℕ) : ℝ := 1 / (4 * (q + 1))

/-- A concrete inverse-polynomial lower bound for the Gram matrix and
for each of the slack terms `1 - 2 * colors * eta`. -/
theorem gramEntry_margin (q colors : ℕ) (hcolors : colors ≤ q + 1)
    (z : Fin q → ℝ) (a : ℝ) :
    let eta := gramEntry q
    0 < eta ∧
    eta / 2 * (a ^ 2 + ∑ i, z i ^ 2) ≤
      a ^ 2 + 2 * eta * a * (∑ i, z i) + eta * ∑ i, z i ^ 2 ∧
    1 / 2 ≤ 1 - 2 * colors * eta := by
  let eta := gramEntry q
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have heta : 0 < eta := by unfold eta gramEntry; positivity
  have hprod : 4 * eta * ((q : ℝ) + 1) = 1 := by
    unfold eta gramEntry
    field_simp
  have hetaOne : eta ≤ 1 := by nlinarith
  have hsmall : 4 * eta * q ≤ 1 := by linarith
  have hc : (colors : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hcolors
  refine ⟨heta, arrowhead_lower q z a eta heta.le hetaOne hsmall, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hc heta.le]

end ThetaFeasibility
