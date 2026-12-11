import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.NormDetectorTransversals

/-- Products of conjugates detect a positive instance precisely when every
    transversal of the lists contains a nonzero detector. -/
theorem exists_nonzero_product_iff {ι R : Type*} [CommRing R] [IsDomain R]
    (J : ι → Type*) [∀ i, Fintype (J i)] (f : ∀ i, J i → R) :
    (∃ i, (∏ j : J i, f i j) ≠ 0) ↔
      ∀ a : ∀ i, J i, ∃ i, f i (a i) ≠ 0 := by
  classical
  constructor
  · rintro ⟨i, hi⟩ a
    exact ⟨i, fun heq =>
      hi (Finset.prod_eq_zero (Finset.mem_univ (a i)) heq)⟩
  · intro h
    by_contra! hz
    have hz' (i : ι) : ∃ j : J i, f i j = 0 := by
      simpa only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] using hz i
    choose a ha using hz'
    obtain ⟨i, hi⟩ := h a
    exact hi (ha i)

theorem product_fixed_of_permutation {ι R : Type*} [Fintype ι] [CommRing R]
    (σ : R ≃+* R) (e : Equiv.Perm ι) (f : ι → R)
    (he : ∀ i, σ (f i) = f (e i)) :
    σ (∏ i, f i) = ∏ i, f i := by
  rw [map_prod]
  simp_rw [he]
  exact Equiv.prod_comp e f

theorem row_column_scale_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r c : ι → R) :
    (Matrix.of (fun i j => r i * A i j * c j)).det =
      (∏ i, r i) * A.det * (∏ j, c j) := by
  have h : Matrix.of (fun i j => r i * A i j * c j) =
      Matrix.diagonal r * A * Matrix.diagonal c := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

theorem row_column_scale_det_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] (A : Matrix ι ι R) (r c : ι → R)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    (Matrix.of (fun i j => r i * A i j * c j)).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [row_column_scale_det]
  simp [Finset.prod_eq_zero_iff, hr, hc]

#print axioms exists_nonzero_product_iff
#print axioms product_fixed_of_permutation
#print axioms row_column_scale_det
#print axioms row_column_scale_det_ne_zero

end PEqualNP.Research.NormDetectorTransversals
