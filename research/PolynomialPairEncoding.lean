import Mathlib

namespace PEqualNP.Research.PolynomialPairEncoding

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Distinct multiplicands define graph subspaces with no common nonzero shift. -/
theorem privateDirection {u v a : R} (different : u ≠ v) (product : u * a = v * a) :
    a = 0 := by
  have hz : (u - v) * a = 0 := by rw [sub_mul, product, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr different)

variable [CharP R 2]

/-- A nonzero pair sum and a cube sum determine the unordered pair in characteristic two. -/
theorem cubePair {u v s : R} (hs : s ≠ 0)
    (h : u ^ 3 + (u + s) ^ 3 = v ^ 3 + (v + s) ^ 3) : u = v ∨ u = v + s := by
  have twoZero : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have twice (x : R) : x + x = 0 := by rw [← two_mul, twoZero, zero_mul]
  have zero : s * (u + v) * (u + v + s) = 0 := by
    linear_combination h + (-(u ^ 3) + v ^ 3 + s * (-(u ^ 2) + u * v + 2 * v ^ 2) +
      s ^ 2 * (-u + 2 * v)) * twoZero
  rcases mul_eq_zero.mp zero with first | second
  · have uv : u + v = 0 := (mul_eq_zero.mp first).resolve_left hs
    left
    calc u = (u + v) + v := by rw [add_assoc, twice, add_zero]
         _ = v := by rw [uv, zero_add]
  · have uv : u + (v + s) = 0 := by simpa [add_assoc] using second
    right
    calc u = (u + (v + s)) + (v + s) := by rw [add_assoc, twice, add_zero]
         _ = v + s := by rw [uv, zero_add]

end PEqualNP.Research.PolynomialPairEncoding

#print axioms PEqualNP.Research.PolynomialPairEncoding.privateDirection
#print axioms PEqualNP.Research.PolynomialPairEncoding.cubePair
