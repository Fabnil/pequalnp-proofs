import Mathlib

namespace PEqualNP.Research.CubicReflection

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

def evaluate (c : R) (a : ι → R) (b : ι × ι → R) (d : ι × ι × ι → R)
    (x : ι → R) : R :=
  c + (∑ i, a i * x i) + (∑ ij, b ij * (x ij.1 * x ij.2)) +
    ∑ ijk, d ijk * (x ijk.1 * x ijk.2.1 * x ijk.2.2)

def reflectionCorrection (c : R) (a : ι → R) (b : ι × ι → R)
    (d : ι × ι × ι → R) (x : ι → R) : R :=
  2 * c - 1 + (∑ i, a i) +
      (∑ ij, b ij * (1 - x ij.1 - x ij.2 + 2 * x ij.1 * x ij.2)) +
    ∑ ijk, d ijk * (1 - x ijk.1 - x ijk.2.1 - x ijk.2.2 +
      x ijk.1 * x ijk.2.1 + x ijk.1 * x ijk.2.2 + x ijk.2.1 * x ijk.2.2)

theorem reflection_difference (c : R) (a : ι → R) (b : ι × ι → R)
    (d : ι × ι × ι → R) (x : ι → R) :
    evaluate c a b d x + evaluate c a b d (fun i ↦ 1 - x i) - 1 =
      reflectionCorrection c a b d x := by
  have h₁ : (∑ i, a i * x i) + (∑ i, a i * (1 - x i)) = ∑ i, a i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have h₂ : (∑ ij : ι × ι, b ij * (x ij.1 * x ij.2)) +
      (∑ ij : ι × ι, b ij * ((1 - x ij.1) * (1 - x ij.2))) =
      ∑ ij : ι × ι, b ij * (1 - x ij.1 - x ij.2 + 2 * x ij.1 * x ij.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have h₃ : (∑ ijk : ι × ι × ι, d ijk * (x ijk.1 * x ijk.2.1 * x ijk.2.2)) +
      (∑ ijk : ι × ι × ι, d ijk * ((1 - x ijk.1) * (1 - x ijk.2.1) * (1 - x ijk.2.2))) =
      ∑ ijk : ι × ι × ι, d ijk * (1 - x ijk.1 - x ijk.2.1 - x ijk.2.2 +
        x ijk.1 * x ijk.2.1 + x ijk.1 * x ijk.2.2 + x ijk.2.1 * x ijk.2.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  unfold evaluate reflectionCorrection
  change _ = _
  rw [← h₁, ← h₂, ← h₃]
  ring

theorem select_reflected_or_original (z c : R) (a : ι → R) (b : ι × ι → R)
    (d : ι × ι × ι → R) (x : ι → R) :
    evaluate c a b d x - (1 - z) * reflectionCorrection c a b d x =
      (1 - z) * (1 - evaluate c a b d (fun i ↦ 1 - x i)) + z * evaluate c a b d x := by
  rw [← reflection_difference]
  ring

theorem ordered_bit_second_difference {a b c d : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    -1 ≤ d - b - c + a ∧ d - b - c + a ≤ 1 := by
  omega

theorem preparatory_leading_gate_coefficients {p L R : ℤ}
    (hp : 4 < p) (hL : -1 ≤ L ∧ L ≤ 1) (hR : -1 ≤ R ∧ R ≤ 1)
    (hdiv : p ∣ R - L - 2) : L = -1 ∧ R = 1 := by
  obtain ⟨j, hj⟩ := hdiv
  have hzero : j = 0 := by
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have h : p * j ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have h : p * 1 ≤ p * j := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rw [hzero, mul_zero] at hj
  omega

end PEqualNP.Research.CubicReflection

#print axioms PEqualNP.Research.CubicReflection.reflection_difference
#print axioms PEqualNP.Research.CubicReflection.select_reflected_or_original
#print axioms PEqualNP.Research.CubicReflection.ordered_bit_second_difference
#print axioms PEqualNP.Research.CubicReflection.preparatory_leading_gate_coefficients
