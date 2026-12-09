import Mathlib

namespace PEqualNP.Research.AffineCoverCodimension

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- There is a linear form on differences from a point outside an affine space
which is nonzero on every point of that affine space. -/
theorem exists_form_separating_point (A : AffineSubspace F P) (p : P) (hp : p ∉ A) :
    ∃ f : V →ₗ[F] F, ∀ a ∈ A, f (a -ᵥ p) ≠ 0 := by
  classical
  by_cases nonempty : (A : Set P).Nonempty
  · obtain ⟨a, ha⟩ := nonempty
    have outside : a -ᵥ p ∉ A.direction :=
      fun h => hp ((AffineSubspace.vsub_left_mem_direction_iff_mem ha p).mp h)
    obtain ⟨f, fne, fzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    refine ⟨f, fun y hy => ?_⟩
    have fy : f (y -ᵥ a) = 0 := by
      have hm : f (y -ᵥ a) ∈ A.direction.map f :=
        Submodule.mem_map_of_mem (AffineSubspace.vsub_mem_direction hy ha)
      rw [fzero] at hm
      exact (Submodule.mem_bot F).mp hm
    rw [← vsub_add_vsub_cancel y a p, map_add, fy, zero_add]
    exact fne
  · exact ⟨0, fun a ha => (nonempty ⟨a, ha⟩).elim⟩

/-- An affine cover member with an exclusive point cuts codimension at most
the number of other cover members inside the covered affine space. -/
theorem finrank_le_finrank_inf_add_card_sub_one [FiniteDimensional F V]
    {I : Type*} [Fintype I] (C : AffineSubspace F P)
    (parts : I → AffineSubspace F P) (i : I) (p : P) (hp : p ∈ C)
    (cover : ∀ x ∈ C, ∃ j, x ∈ parts j)
    (exclusive : ∀ j, j ≠ i → p ∉ parts j) :
    Module.finrank F C.direction ≤
      Module.finrank F (C ⊓ parts i).direction + (Fintype.card I - 1) := by
  classical
  have pi : p ∈ parts i := by
    obtain ⟨j, hj⟩ := cover p hp
    by_cases h : j = i
    · simpa [h] using hj
    · exact (exclusive j h hj).elim
  choose form separated using
    fun j : {j : I // j ≠ i} => exists_form_separating_point (parts j) p (exclusive j j.2)
  let test : C.direction →ₗ[F] ({j : I // j ≠ i} → F) :=
    LinearMap.pi fun j => (form j).comp C.direction.subtype
  let incl : test.ker →ₗ[F] V := C.direction.subtype.comp test.ker.subtype
  have kerIn (w : test.ker) : incl w ∈ (C ⊓ parts i).direction := by
    let x := incl w +ᵥ p
    have xC : x ∈ C :=
      AffineSubspace.vadd_mem_of_mem_direction w.val.property hp
    obtain ⟨j, xj⟩ := cover x xC
    have eq : j = i := by
      by_contra hn
      have atJ := congrFun (LinearMap.mem_ker.mp w.property) (⟨j, hn⟩ : {j : I // j ≠ i})
      exact separated ⟨j, hn⟩ x xj (by simpa [x, incl, test] using atJ)
    have xi : x ∈ parts i := by simpa [eq] using xj
    have hx : x ∈ C ⊓ parts i := ⟨xC, xi⟩
    have hpi : p ∈ C ⊓ parts i := ⟨hp, pi⟩
    simpa [x] using AffineSubspace.vsub_mem_direction hx hpi
  let toIntersection : test.ker →ₗ[F] (C ⊓ parts i).direction :=
    incl.codRestrict _ kerIn
  have injective : Function.Injective toIntersection := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : (C ⊓ parts i).direction => (u : V)) h
  have kerBound := LinearMap.finrank_le_finrank_of_injective injective
  have rankBound : Module.finrank F test.range ≤ Fintype.card I - 1 := by
    calc
      _ ≤ Module.finrank F ({j : I // j ≠ i} → F) := test.range.finrank_le
      _ = Fintype.card I - 1 := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp
  have rankNullity := test.finrank_range_add_finrank_ker
  omega

end PEqualNP.Research.AffineCoverCodimension

#print axioms PEqualNP.Research.AffineCoverCodimension.finrank_le_finrank_inf_add_card_sub_one
