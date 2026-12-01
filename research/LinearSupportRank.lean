import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace PEqualNP.CircuitLowerBounds.LinearSupportRank

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype I]

private def coordinateForm (T : V →ₗ[F] I → F) (i : I) : Module.Dual F V :=
  (LinearMap.proj i).comp T

omit [Fintype I] in
private theorem coordinates_span_dual (T : V →ₗ[F] I → F) (inj : Function.Injective T) :
    Submodule.span F (Set.range (coordinateForm T)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro v nonzero
  have detection : ∃ i, T v i ≠ 0 := by
    by_contra! vanishes
    apply nonzero
    apply inj
    funext i
    simpa using vanishes i
  obtain ⟨i, hi⟩ := detection
  exact ⟨coordinateForm T i, ⟨i, rfl⟩, hi⟩

open Classical in
/-- An injective linear coordinate representation has a word whose support
contains at least as many coordinates as the dimension of its domain. -/
theorem exists_support_ge_finrank (T : V →ₗ[F] I → F) (inj : Function.Injective T) :
    ∃ v, Module.finrank F V ≤ (Finset.univ.filter (fun i => T v i ≠ 0)).card := by
  obtain ⟨J, index, distinct, span, independent⟩ :=
    exists_linearIndependent' F (coordinateForm T)
  let _ : Finite J := Finite.of_injective index distinct
  let _ : Fintype J := Fintype.ofFinite J
  have spans : Submodule.span F (Set.range (coordinateForm T ∘ index)) = ⊤ :=
    span.trans (coordinates_span_dual T inj)
  let basis : Module.Basis J F (Module.Dual F V) := Module.Basis.mk independent spans.ge
  let allOnes : Module.Dual F (Module.Dual F V) := ∑ j, basis.coord j
  let v := (Module.evalEquiv F V).symm allOnes
  have atOne (j : J) : T v (index j) = 1 := by
    change (coordinateForm T (index j)) v = 1
    rw [show coordinateForm T (index j) = basis j by simp [basis]]
    change basis j ((Module.evalEquiv F V).symm allOnes) = 1
    rw [Module.apply_evalEquiv_symm_apply]
    simp [allOnes, Module.Basis.coord_apply, LinearMap.sum_apply]
  let nonzero := Finset.univ.filter (fun i => T v i ≠ 0)
  let witness (j : J) : ↥nonzero := ⟨index j, by simp [nonzero, atOne]⟩
  have injection : Function.Injective witness := fun _ _ h =>
    distinct (congrArg Subtype.val h)
  have card : Fintype.card J = Module.finrank F V :=
    (Module.finrank_eq_card_basis basis).symm.trans Subspace.dual_finrank_eq
  refine ⟨v, ?_⟩
  rw [← card]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective witness injection

end PEqualNP.CircuitLowerBounds.LinearSupportRank
