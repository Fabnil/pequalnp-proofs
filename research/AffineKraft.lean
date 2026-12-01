import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace PEqualNP.CircuitLowerBounds.AffineKraft

private theorem half_lt_a {a : ℝ} (ha : (2 : ℝ)⁻¹ ≤ a) : 0 < a :=
  lt_of_lt_of_le (by norm_num) ha

private theorem rate_mul_weight {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((2 * a)⁻¹) ^ n * a ^ n = ((2 : ℝ)⁻¹) ^ n := by
  rw [← mul_pow, mul_inv, ← div_eq_mul_inv, div_mul_cancel₀ _ ha.ne']

/-- Above the cutoff, binary mass is bounded by rescaled Kraft weight. -/
theorem mass_le_rate_mul_weight {a : ℝ} (ha : (2 : ℝ)⁻¹ ≤ a) {n c : ℕ} (hnc : n ≤ c) :
    ((2 : ℝ)⁻¹) ^ c ≤ ((2 * a)⁻¹) ^ n * a ^ c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnc
  calc
    ((2 : ℝ)⁻¹) ^ (n + k)
        = ((2 : ℝ)⁻¹) ^ n * ((2 : ℝ)⁻¹) ^ k := by rw [pow_add]
    _ ≤ ((2 : ℝ)⁻¹) ^ n * a ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha k) (by positivity)
    _ = ((2 * a)⁻¹) ^ n * a ^ (n + k) := by
      rw [pow_add, ← mul_assoc, rate_mul_weight (half_lt_a ha)]

/-- Clipping at rank n preserves the leafwise Kraft bound at scale (2a)⁻ⁿ. -/
theorem clipped_mass_le_rate_mul_weight {a : ℝ}
    (ha : (2 : ℝ)⁻¹ ≤ a) (ha₁ : a ≤ 1) (n c : ℕ) :
    min (((2 : ℝ)⁻¹) ^ c) (((2 : ℝ)⁻¹) ^ n) ≤ ((2 * a)⁻¹) ^ n * a ^ c := by
  rcases le_total c n with hcn | hnc
  · have ha₀ := (half_lt_a ha).le
    calc
      min (((2 : ℝ)⁻¹) ^ c) (((2 : ℝ)⁻¹) ^ n) ≤ ((2 : ℝ)⁻¹) ^ n := min_le_right _ _
      _ = ((2 * a)⁻¹) ^ n * a ^ n := (rate_mul_weight (half_lt_a ha) n).symm
      _ ≤ ((2 * a)⁻¹) ^ n * a ^ c :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha₀ ha₁ hcn) (by positivity)
  · exact (min_le_left _ _).trans (mass_le_rate_mul_weight ha hnc)

/-- The sum of the mass-or-spectrum bounds on any finite family of leaves. -/
theorem sum_clipped_mass_le {ι : Type*} (leaves : Finset ι) (rank : ι → ℕ) (n : ℕ)
    {a : ℝ} (ha : (2 : ℝ)⁻¹ ≤ a) (ha₁ : a ≤ 1)
    (hKraft : ∑ i ∈ leaves, a ^ rank i ≤ 1) :
    ∑ i ∈ leaves, min (((2 : ℝ)⁻¹) ^ rank i) (((2 : ℝ)⁻¹) ^ n) ≤
      ((2 * a)⁻¹) ^ n := by
  calc
    _ ≤ ∑ i ∈ leaves, ((2 * a)⁻¹) ^ n * a ^ rank i :=
      Finset.sum_le_sum fun i _ ↦ clipped_mass_le_rate_mul_weight ha ha₁ n (rank i)
    _ = ((2 * a)⁻¹) ^ n * ∑ i ∈ leaves, a ^ rank i := (Finset.mul_sum ..).symm
    _ ≤ ((2 * a)⁻¹) ^ n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hKraft
        (show 0 ≤ ((2 * a)⁻¹) ^ n by positivity)

/-- Aggregate absolute discrepancy when every leaf admits a mass bound and a spectral bound. -/
theorem abs_sum_le {ι : Type*} (leaves : Finset ι) (rank : ι → ℕ)
    (contribution : ι → ℝ) (n : ℕ) {a : ℝ}
    (ha : (2 : ℝ)⁻¹ ≤ a) (ha₁ : a ≤ 1) (hKraft : ∑ i ∈ leaves, a ^ rank i ≤ 1)
    (hMass : ∀ i ∈ leaves, |contribution i| ≤ ((2 : ℝ)⁻¹) ^ rank i)
    (hSpectrum : ∀ i ∈ leaves, |contribution i| ≤ ((2 : ℝ)⁻¹) ^ n) :
    |∑ i ∈ leaves, contribution i| ≤ ((2 * a)⁻¹) ^ n := by
  calc
    _ ≤ ∑ i ∈ leaves, |contribution i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ leaves, min (((2 : ℝ)⁻¹) ^ rank i) (((2 : ℝ)⁻¹) ^ n) :=
      Finset.sum_le_sum fun i hi ↦ le_min (hMass i hi) (hSpectrum i hi)
    _ ≤ _ := sum_clipped_mass_le leaves rank n ha ha₁ hKraft

/-- Thin out deep leaves at a rank cutoff and charge the discarded binary mass. -/
theorem deep_mass_le {ι : Type*} (leaves : Finset ι) (rank : ι → ℕ) (cutoff : ℕ)
    {a : ℝ} (ha : (2 : ℝ)⁻¹ ≤ a) (hKraft : ∑ i ∈ leaves, a ^ rank i ≤ 1) :
    ∑ i ∈ leaves.filter (fun i ↦ cutoff ≤ rank i), ((2 : ℝ)⁻¹) ^ rank i ≤
      ((2 * a)⁻¹) ^ cutoff := by
  let deep := leaves.filter (fun i ↦ cutoff ≤ rank i)
  have hdeep : ∑ i ∈ deep, a ^ rank i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)).trans
      hKraft
  calc
    _ ≤ ∑ i ∈ deep, ((2 * a)⁻¹) ^ cutoff * a ^ rank i :=
      Finset.sum_le_sum fun i hi ↦ mass_le_rate_mul_weight ha (Finset.mem_filter.mp hi).2
    _ = ((2 * a)⁻¹) ^ cutoff * ∑ i ∈ deep, a ^ rank i := (Finset.mul_sum ..).symm
    _ ≤ ((2 * a)⁻¹) ^ cutoff := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdeep
        (show 0 ≤ ((2 * a)⁻¹) ^ cutoff by positivity)

/-- Keeping only leaves at rank at most t produces at most 2ᵗ leaves. -/
theorem shallow_card_le {ι : Type*} (leaves : Finset ι) (rank : ι → ℕ) (cutoff : ℕ)
    {a : ℝ} (ha : (2 : ℝ)⁻¹ ≤ a) (ha₁ : a ≤ 1)
    (hKraft : ∑ i ∈ leaves, a ^ rank i ≤ 1) :
    (leaves.filter (fun i ↦ rank i ≤ cutoff)).card ≤ 2 ^ cutoff := by
  let shallow := leaves.filter (fun i ↦ rank i ≤ cutoff)
  have ha₀ := (half_lt_a ha).le
  have hfilter : ∑ i ∈ shallow, a ^ rank i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)).trans
      hKraft
  have hweight : (shallow.card : ℝ) * (((2 : ℝ)⁻¹) ^ cutoff) ≤ 1 := calc
    _ = ∑ _i ∈ shallow, ((2 : ℝ)⁻¹) ^ cutoff := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ shallow, a ^ rank i := Finset.sum_le_sum fun i hi ↦
      (pow_le_pow_left₀ (by norm_num) ha cutoff).trans
        (pow_le_pow_of_le_one ha₀ ha₁ (Finset.mem_filter.mp hi).2)
    _ ≤ 1 := hfilter
  have hcard : (shallow.card : ℝ) ≤ (2 : ℝ) ^ cutoff := by
    have hpow : 0 < ((2 : ℝ)⁻¹) ^ cutoff := by positivity
    simpa only [one_div, ← inv_pow, inv_inv] using (le_div_iff₀ hpow).2 hweight
  exact_mod_cast hcard

end PEqualNP.CircuitLowerBounds.AffineKraft
