import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

namespace PEqualNP.CircuitLowerBounds.PublicMomentProjection

variable {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A label outside the span of the selected readings can be appended to
their surjective map. The domain may be the directions of a public fiber. -/
theorem independent_label_surjective (A : V →ₗ[K] W) (label : V →ₗ[K] K)
    (surjective : Function.Surjective A)
    (independent : ¬ ∃ L : W →ₗ[K] K, L.comp A = label) :
    Function.Surjective (A.prod label) := by
  classical
  have separating : ∃ v : V, A v = 0 ∧ label v ≠ 0 := by
    by_contra! h
    have kernel : LinearMap.ker A ≤ LinearMap.ker label := by
      intro v hv
      exact LinearMap.mem_ker.mpr (h v (LinearMap.mem_ker.mp hv))
    let L := ((LinearMap.ker A).liftQ label kernel).comp
      (A.quotKerEquivOfSurjective surjective).symm.toLinearMap
    apply independent
    refine ⟨L, ?_⟩
    ext v
    simp [L]
  obtain ⟨v, zero, nonzero⟩ := separating
  rintro ⟨values, bit⟩
  obtain ⟨x, hx⟩ := surjective values
  let correction : K := (bit - label x) / label v
  refine ⟨x + correction • v, Prod.ext ?_ ?_⟩
  · simp [map_add, map_smul, hx, zero]
  · have fixed : correction * label v = bit - label x :=
      div_mul_cancel₀ _ nonzero
    change label (x + correction • v) = bit
    rw [map_add, map_smul, smul_eq_mul, fixed]
    abel

variable [AddCommGroup Y] [Module K Y]

/-- Translation is a bijection between any two fibers of a surjective
linear map. In a finite domain it proves exact, rather than approximate,
uniformity of the readings even after fixing the additional label. -/
noncomputable def fiberEquiv (A : V →ₗ[K] Y) (surjective : Function.Surjective A)
    (left right : Y) : {x : V // A x = left} ≃ {x : V // A x = right} := by
  classical
  let v := Classical.choose (surjective (right - left))
  have hv : A v = right - left := Classical.choose_spec (surjective (right - left))
  refine {
    toFun := fun x => ⟨x + v, ?_⟩
    invFun := fun x => ⟨x - v, ?_⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
    right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  · rw [map_add, x.property, hv]
    abel
  · rw [map_sub, x.property, hv]
    abel

/-- Every pattern of the selected readings and the label has the same
number of preimages, uniformly in both the pattern and label values. -/
theorem independent_label_fibers_same_size [Fintype V] [DecidableEq W] [DecidableEq K]
    (A : V →ₗ[K] W) (label : V →ₗ[K] K)
    (surjective : Function.Surjective A)
    (independent : ¬ ∃ L : W →ₗ[K] K, L.comp A = label) (left right : W × K) :
    Fintype.card {x : V // (A.prod label) x = left} =
      Fintype.card {x : V // (A.prod label) x = right} := by
  exact Fintype.card_congr (fiberEquiv (A.prod label)
    (independent_label_surjective A label surjective independent) left right)

end PEqualNP.CircuitLowerBounds.PublicMomentProjection
