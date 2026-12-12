import Mathlib

open scoped BigOperators Classical

namespace PEqualNP.Research.FieldMaskBox

private def sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem sign_add_one (b : ZMod 2) : sign (b + 1) = -sign b := by
  fin_cases b <;> decide

variable {K : Type*} [Field K]

private theorem mask_sum [Fintype K] (ℓ : K →+ ZMod 2) (hℓ : ℓ 1 = 1) (a : K) :
    (∑ seed : K, sign (ℓ (seed * a))) = if a = 0 then (Fintype.card K : ℤ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, sign]
  · let f (seed : K) : ℤ := sign (ℓ (seed * a))
    have hshift (seed : K) : f (seed + a⁻¹) = -f seed := by
      dsimp [f]
      rw [add_mul, inv_mul_cancel₀ ha, map_add, hℓ, sign_add_one]
    have hsum := Equiv.sum_comp (Equiv.addRight a⁻¹) f
    change (∑ seed : K, f (seed + a⁻¹)) = ∑ seed : K, f seed at hsum
    simp_rw [hshift] at hsum
    rw [Finset.sum_neg_distrib] at hsum
    simp only [ite_eq_right ha]
    change (∑ seed : K, f seed) = 0
    omega

/-- A uniform mask cancels each nonzero product of the group differences. -/
theorem sum_mask_product [Fintype K] {ι : Type*} [Fintype ι]
    (ℓ : K →+ ZMod 2) (hℓ : ℓ 1 = 1) (z : ι → K) :
    (∑ seed : K, (if ℓ (seed * ∏ i, z i) = 0 then (1 : ℤ) else -1)) =
      if ∃ i, z i = 0 then (Fintype.card K : ℤ) else 0 := by
  have hzero : (∏ i, z i) = 0 ↔ ∃ i, z i = 0 := by
    simp [Finset.prod_eq_zero_iff]
  simpa [sign, hzero] using mask_sum ℓ hℓ (∏ i, z i)

private theorem cube_product {ι R : Type*} [Fintype ι] [CommSemiring R] (x y : ι → R) :
    (∑ ε : ι → Bool, ∏ i, if ε i then x i else y i) = ∏ i, (x i + y i) := by
  classical
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i e => if e then x i else y i)
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_bool, add_comm] using h

/-- The full group derivative is the character of a product of differences. -/
theorem cube_mask_derivative {ι : Type*} [Fintype ι] (ℓ : K →+ ZMod 2)
    (seed : K) (x y : ι → K) :
    (∑ ε : ι → Bool, ℓ (seed * ∏ i, if ε i then x i else y i)) =
      ℓ (seed * ∏ i, (x i + y i)) := by
  rw [← map_sum, ← Finset.mul_sum, cube_product]

/-- Summing the masked box signs counts exactly the boxes with a zero difference. -/
theorem sum_masked_boxes [Fintype K] {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (ℓ : K →+ ZMod 2) (hℓ : ℓ 1 = 1) (x y : Ω → ι → K) :
    (∑ b : Ω, ∑ seed : K,
      (if (∑ ε : ι → Bool, ℓ (seed * ∏ i, if ε i then x b i else y b i)) = 0
        then (1 : ℤ) else -1)) =
      (Fintype.card K : ℤ) * ((Finset.univ.filter fun b => ∃ i, x b i + y b i = 0).card : ℤ) := by
  simp_rw [cube_mask_derivative, sum_mask_product ℓ hℓ]
  simp [Finset.sum_ite, mul_comm]

#print axioms sum_mask_product
#print axioms cube_mask_derivative
#print axioms sum_masked_boxes

end PEqualNP.Research.FieldMaskBox
