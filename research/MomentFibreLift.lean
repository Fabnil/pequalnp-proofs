import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace MomentFibreLift

/-- Prescribing an integral multiple of one tail column in each fibre
lifts a base moment kernel vector to an exact mixed moment kernel. -/
theorem mixed_sum_zero {X Y I J R : Type*} [Fintype X] [Fintype Y] [CommRing R]
    (base : I → X → R) (tail : J → Y → R)
    (delta : X → Y → R) (g : X → R) (anchor : Y)
    (fibre : ∀ x j, ∑ y, tail j y * delta x y = g x * tail j anchor)
    (baseKernel : ∀ i, ∑ x, base i x * g x = 0)
    (i : I) (j : J) :
    ∑ x, ∑ y, base i x * tail j y * delta x y = 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, fibre, ← mul_assoc]
  rw [← Finset.sum_mul, baseKernel i, zero_mul]

end MomentFibreLift
