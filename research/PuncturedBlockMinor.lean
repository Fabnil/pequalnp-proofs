import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

open Matrix

namespace PuncturedBlockMinor

/-- The complementary minor in the inverse times the full determinant
is the retained minor's determinant. Rows and columns are already ordered
with the retained block first. -/
theorem det_mul_inverse_complement
    {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] (A : Matrix I I R) (B : Matrix I J R)
    (C : Matrix J I R) (D : Matrix J J R)
    [Invertible A] [Invertible (fromBlocks A B C D)] :
    (fromBlocks A B C D).det * ((⅟(fromBlocks A B C D)).toBlocks₂₂).det = A.det := by
  let := invertibleOfFromBlocks₁₁Invertible A B C D
  rw [invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂, det_fromBlocks₁₁, mul_assoc,
    ← det_mul, mul_invOf_self, det_one, mul_one]

/-- Multiplication by a lower-triangular matrix preserves the span of
each block of rows of degree at most a given value. -/
theorem product_eq_degree_subsum
    {q : ℕ} {X R : Type*} [Semiring R] (degree : Fin q → ℕ)
    (order : Monotone degree) (B : Matrix (Fin q) (Fin q) R)
    (R₀ : Matrix (Fin q) X R) (triangular : ∀ i j, i < j → B i j = 0)
    (i : Fin q) (x : X) :
    (B * R₀) i x = ∑ j ∈ Finset.univ.filter (fun j => degree j ≤ degree i),
      B i j * R₀ j x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : degree j ≤ degree i
  · simp [h]
  · have lt : i < j := lt_of_not_ge (fun le => h (order le))
    simp [h, triangular i j lt]

end PuncturedBlockMinor
