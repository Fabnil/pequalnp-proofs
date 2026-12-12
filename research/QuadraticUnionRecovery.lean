import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Abel

namespace PNP.QuadraticUnionRecovery

section Affine

variable {F V P : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddTorsor V P]

/-- A translation along the first component and across the second isolates
the first component inside the union. -/
theorem mem_union_and_translate_iff_mem_left (A B : AffineSubspace F P) (v : V)
    (hvA : v ∈ A.direction) (hvB : v ∉ B.direction) (x : P) :
    ((x ∈ A ∨ x ∈ B) ∧ (v +ᵥ x ∈ A ∨ v +ᵥ x ∈ B)) ↔ x ∈ A := by
  constructor
  · rintro ⟨hxA | hxB, htxA | htxB⟩
    · exact hxA
    · exact hxA
    · simpa using A.vadd_mem_of_mem_direction (neg_mem hvA) htxA
    · exact (hvB (by simpa using B.vsub_mem_direction htxB hxB)).elim
  · intro hxA
    exact ⟨Or.inl hxA, Or.inl (A.vadd_mem_of_mem_direction hvA hxA)⟩

end Affine

section Polar

variable {K V E : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

variable (f : V → E) (B : V →ₗ[K] V →ₗ[K] E)
  (polar : ∀ u v, B u v = f (u + v) - f u - f v + f 0)

include polar

private theorem shift_difference (x a v : V) (hx : f x = 0) (ha : f a = 0) :
    f (x + v) - f (a + v) = B (x - a) v := by
  rw [map_sub, LinearMap.sub_apply, polar x v, polar a v, hx, ha]
  abel

/-- Testing a translated sample against a quadratic condition is equivalent
to a base-point test and linear tests on the span of the sample differences. -/
theorem shifted_samples_iff_base_and_radical (sample : Set V) (a : V) (ha : a ∈ sample)
    (zeros : ∀ x ∈ sample, f x = 0) (v : V) :
    (∀ x ∈ sample, f (x + v) = 0) ↔
      f (a + v) = 0 ∧ ∀ w ∈ Submodule.span K ((fun x => x - a) '' sample), B w v = 0 := by
  let L : V →ₗ[K] E :=
    { toFun := fun w => B w v
      map_add' := by simp
      map_smul' := by simp }
  constructor
  · intro shiftZeros
    refine ⟨shiftZeros a ha, ?_⟩
    have inclusion : Submodule.span K ((fun x => x - a) '' sample) ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      change B (x - a) v = 0
      rw [← shift_difference f B polar x a v (zeros x hx) (zeros a ha),
        shiftZeros x hx, shiftZeros a ha, sub_self]
    intro w hw
    exact inclusion hw
  · rintro ⟨baseZero, radical⟩ x hx
    have hspan : x - a ∈ Submodule.span K ((fun x => x - a) '' sample) :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    have difference := shift_difference f B polar x a v (zeros x hx) (zeros a ha)
    rw [baseZero, sub_zero, radical (x - a) hspan] at difference
    exact difference

/-- If the polar vanishes on an entire subspace, evaluating the function
along that subspace from a zero of the function is additive. -/
theorem shifted_additive_on_isotropic (U : Submodule K V) (a : V) (ha : f a = 0)
    (isotropic : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) (u : V) (hu : u ∈ U) (v : V) (hv : v ∈ U) :
    f (a + (u + v)) = f (a + u) + f (a + v) := by
  rw [← add_assoc]
  apply sub_eq_zero.mp
  calc
    _ = (f ((a + u) + v) - f (a + u) - f v + f 0) -
        (f (a + v) - f a - f v + f 0) - f a := by abel
    _ = B (a + u) v - B a v - f a := by rw [polar (a + u) v, polar a v]
    _ = 0 := by
      rw [map_add, LinearMap.add_apply, isotropic u hu v hv, add_zero, sub_self, ha, sub_zero]

end Polar

end PNP.QuadraticUnionRecovery

#print axioms PNP.QuadraticUnionRecovery.mem_union_and_translate_iff_mem_left
#print axioms PNP.QuadraticUnionRecovery.shifted_samples_iff_base_and_radical
#print axioms PNP.QuadraticUnionRecovery.shifted_additive_on_isotropic
