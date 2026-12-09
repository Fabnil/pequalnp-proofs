import Mathlib

namespace LocalFactorFibers

variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
variable [AddCommGroup N] [Module F N]

/-- Translation by any solution identifies its fiber with the kernel. -/
def fiberEquivKer (L : M →ₗ[F] N) (x₀ : M) :
    { x : M // L x = L x₀ } ≃ L.ker where
  toFun x := ⟨x - x₀, by simp [x.property]⟩
  invFun z := ⟨z + x₀, by simp [LinearMap.mem_ker.mp z.property]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.1 x₀)
  right_inv z := Subtype.ext (add_sub_cancel_right z.1 x₀)

/-- A nonempty fiber has the cardinality of the kernel. -/
theorem card_fiber (L : M →ₗ[F] N) {y : N} (hy : y ∈ L.range) :
    Nat.card { x : M // L x = y } = Nat.card L.ker := by
  obtain ⟨x₀, rfl⟩ := hy
  exact Nat.card_congr (fiberEquivKer L x₀)

/-- The solutions that avoid a subspace are counted by subtracting
the solutions of the restricted linear system. -/
theorem card_fiber_outside [Finite M] (L : M →ₗ[F] N) (P : Submodule F M)
    {y : N} (hy : y ∈ L.range) :
    Nat.card { x : M // L x = y ∧ x ∉ P } =
      Nat.card L.ker - Nat.card { x : P // L x = y } := by
  classical
  let inside := { x : P // L x = y }
  let outside := { x : M // L x = y ∧ x ∉ P }
  let E : inside ⊕ outside ≃ { x : M // L x = y } :=
    { toFun := Sum.elim (fun x => ⟨x.1.1, x.property⟩) (fun x => ⟨x.1, x.property.1⟩)
      invFun := fun x => if h : x.1 ∈ P then Sum.inl ⟨⟨x.1, h⟩, x.property⟩
        else Sum.inr ⟨x.1, x.property, h⟩
      left_inv := by
        intro x
        cases x with
        | inl x => simp [x.1.property]
        | inr x => simp [x.property.2]
      right_inv := by
        intro x
        by_cases h : x.1 ∈ P <;> simp [h] }
  have htotal := Nat.card_congr E
  rw [Nat.card_sum, card_fiber L hy] at htotal
  change Nat.card outside = Nat.card L.ker - Nat.card inside
  omega

#print axioms card_fiber
#print axioms card_fiber_outside

end LocalFactorFibers
