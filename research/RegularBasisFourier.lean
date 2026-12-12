import Mathlib

open Finset

namespace RegularBasisFourier

variable {I X Θ : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

/-- A regular cover by finite blocks permits the mass of a product
to be bounded by the average powered mass on one block. -/
theorem regular_cover (blocks : I → Finset X) (k : ℕ) (hk : 0 < k)
    (hcover : ∀ x, (univ.filter fun i ↦ x ∈ blocks i).card = k)
    (frequencies : Finset Θ) (F : Θ → X → ℝ) (C : ℝ)
    (hF : ∀ t x, 0 ≤ F t x)
    (hblock : ∀ i, (∑ t ∈ frequencies, ∏ x ∈ blocks i,
        (F t x) ^ ((Fintype.card I : ℝ) / k)) ≤ C) :
    (∑ t ∈ frequencies, ∏ x, F t x) ≤ C := by
  classical
  let m : ℝ := Fintype.card I
  let w : ℝ := m⁻¹
  let r : ℝ := m / k
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos (α := I))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : 0 ≤ w := inv_nonneg.mpr hm.le
  have hweights : ∑ _i : I, w = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  let blockMass (t : Θ) (i : I) := ∏ x ∈ blocks i, (F t x) ^ r
  have hpoint (t : Θ) :
      (∏ x, F t x) ≤ ∑ i, w * blockMass t i := by
    have ham := Real.geom_mean_le_arith_mean_weighted (univ : Finset I)
      (fun _ ↦ w) (blockMass t) (fun _ _ ↦ hw) hweights
      (fun i _ ↦ prod_nonneg fun x _ ↦ Real.rpow_nonneg (hF t x) r)
    apply le_trans _ ham
    apply le_of_eq
    symm
    change (∏ i, (∏ x ∈ blocks i, (F t x) ^ r) ^ w) = ∏ x, F t x
    have hpow (i : I) : (∏ x ∈ blocks i, (F t x) ^ r) ^ w =
        ∏ x ∈ blocks i, (F t x) ^ (r * w) := by
      rw [← Real.finsetProd_rpow _ _ (fun x _ ↦ Real.rpow_nonneg (hF t x) r)]
      apply prod_congr rfl
      intro x _
      rw [Real.rpow_mul (hF t x)]
    simp_rw [hpow]
    have hw' : r * w = (k : ℝ)⁻¹ := by
      dsimp [r, w]
      field_simp [hm.ne', hk'.ne']
    rw [hw']
    rw [prod_comm' (t' := univ) (s' := fun x ↦ univ.filter fun i ↦ x ∈ blocks i)
      (fun _ _ ↦ by simp)]
    apply prod_congr rfl
    intro x _
    rw [prod_const, hcover, ← Real.rpow_natCast,
      ← Real.rpow_mul (hF t x), inv_mul_cancel₀ hk'.ne', Real.rpow_one]
  calc
    _ ≤ ∑ t ∈ frequencies, ∑ i, w * blockMass t i :=
      sum_le_sum fun t _ ↦ hpoint t
    _ = ∑ i, w * ∑ t ∈ frequencies, blockMass t i := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ _i : I, w * C :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hblock i) hw
    _ = C := by rw [← sum_mul, hweights, one_mul]


/-- If every block is a coordinate system, only the one-dimensional
masses appear in the off-zero product bound. -/
theorem off_zero_mass [Fintype Θ] [DecidableEq Θ]
    {R : Type*} [Fintype R] (zero : Θ) (zeroR : R)
    (blocks : I → Finset X) (k : ℕ) (hk : 0 < k)
    (hcover : ∀ x, (univ.filter fun i ↦ x ∈ blocks i).card = k)
    (hcard : ∀ i, (blocks i).card = k)
    (coords : ∀ i, Θ ≃ (↥(blocks i) → R))
    (hzero : ∀ i x, coords i zero x = zeroR)
    (F : Θ → X → ℝ) (f : R → ℝ)
    (hF : ∀ t x, 0 ≤ F t x) (hfzero : f zeroR = 1)
    (hcoord : ∀ i t (x : ↥(blocks i)), F t x = f (coords i t x)) :
    (∑ t ∈ univ.erase zero, ∏ x, F t x) ≤
      (∑ j, (f j) ^ ((Fintype.card I : ℝ) / k)) ^ k - 1 := by
  classical
  let r : ℝ := (Fintype.card I : ℝ) / k
  apply regular_cover blocks k hk hcover (univ.erase zero) F _ hF
  intro i
  let g (t : Θ) := ∏ x ∈ blocks i, (F t x) ^ r
  have hlocal (t : Θ) : g t = ∏ x : ↥(blocks i), f (coords i t x) ^ r := by
    unfold g
    rw [← prod_attach]
    change (∏ x : ↥(blocks i), F t x ^ r) = _
    simp_rw [hcoord]
  have hone : g zero = 1 := by
    rw [hlocal]
    simp [hzero, hfzero]
  have htotal : (∑ t, g t) = (∑ j, f j ^ r) ^ k := by
    simp_rw [hlocal]
    rw [Equiv.sum_comp (coords i) (fun u ↦ ∏ x, f (u x) ^ r)]
    rw [← Fintype.prod_sum (fun (_ : ↥(blocks i)) (j : R) ↦ f j ^ r)]
    simp [hcard]
  have hs := sum_erase_add (s := univ) g (mem_univ zero)
  change ∑ t ∈ univ.erase zero, g t ≤ (∑ j, f j ^ r) ^ k - 1
  rw [htotal, hone] at hs
  linarith only [hs]

end RegularBasisFourier
