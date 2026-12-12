import AffineCoverCodimension

namespace PEqualNP.Research.AffineGapFlat

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddTorsor V P] [FiniteDimensional F V]

/-- A point missed by a finite list of affine spaces lies in a flat that
misses the entire list. Each excluded space costs at most one dimension. -/
theorem exists_gap_flat_of_not_mem
    {I : Type*} [Fintype I] (C : AffineSubspace F P)
    (parts : I → AffineSubspace F P) (p : P) (hp : p ∈ C)
    (outside : ∀ i, p ∉ parts i) :
    ∃ B : AffineSubspace F P, B ≤ C ∧ p ∈ B ∧
      (∀ x ∈ B, ∀ i, x ∉ parts i) ∧
      Module.finrank F C.direction ≤ Module.finrank F B.direction + Fintype.card I := by
  classical
  choose forms separated using fun i =>
    AffineCoverCodimension.exists_form_separating_point (parts i) p (outside i)
  let test : C.direction →ₗ[F] (I → F) :=
    LinearMap.pi fun i => (forms i).comp C.direction.subtype
  let D : Submodule F V := test.ker.map C.direction.subtype
  let B : AffineSubspace F P := AffineSubspace.mk' p D
  have Dle : D ≤ C.direction := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have B_le : B ≤ C := by
    intro x hx
    have hdir : x -ᵥ p ∈ C.direction :=
      Dle (AffineSubspace.mem_mk'.mp hx)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hp
  refine ⟨B, B_le, AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · intro x hx i hit
    obtain ⟨u, hu, hu_eq⟩ := AffineSubspace.mem_mk'.mp hx
    have at_i := congrFun (LinearMap.mem_ker.mp hu) i
    change (u : V) = x -ᵥ p at hu_eq
    exact separated i x hit (by
      rw [← hu_eq]
      simpa [test] using at_i)
  · let incl : test.ker →ₗ[F] V := C.direction.subtype.comp test.ker.subtype
    have intoD (u : test.ker) : incl u ∈ D := by
      refine ⟨(u : C.direction), u.property, ?_⟩
      simp [incl]
    let emb : test.ker →ₗ[F] D := incl.codRestrict D intoD
    have oneToOne : Function.Injective emb := by
      intro u v h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : D => (x : V)) h
    have dimKer := LinearMap.finrank_le_finrank_of_injective oneToOne
    have dimRange : Module.finrank F test.range ≤ Fintype.card I := by
      calc
        _ ≤ Module.finrank F (I → F) := test.range.finrank_le
        _ = Fintype.card I := Module.finrank_fintype_fun_eq_card F
    have rankNullity := test.finrank_range_add_finrank_ker
    change _ ≤ Module.finrank F (AffineSubspace.mk' p D).direction + _
    rw [AffineSubspace.direction_mk']
    omega

/-- A collection smaller than every nonempty uncovered set cannot make a
partially covered orbit full. -/
theorem orbit_subset_iff_without_small_noise {α : Type*} [DecidableEq α]
    (orbit body light holes : Finset α) (gap : ℕ)
    (small : light.card + holes.card < gap)
    (missing : ¬ orbit ⊆ body → gap ≤ (orbit \ body).card) :
    orbit ⊆ body ∪ light ∪ holes ↔ orbit ⊆ body := by
  constructor
  · intro covered
    by_contra incomplete
    have sub : orbit \ body ⊆ light ∪ holes := by
      intro x hx
      obtain ⟨inOrbit, outBody⟩ := Finset.mem_sdiff.mp hx
      have hit := covered inOrbit
      simp only [Finset.mem_union] at hit ⊢
      tauto
    exact (not_lt_of_ge ((missing incomplete).trans
      ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)))) small
  · intro h x hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (h hx))))

end PEqualNP.Research.AffineGapFlat

#print axioms PEqualNP.Research.AffineGapFlat.exists_gap_flat_of_not_mem
#print axioms PEqualNP.Research.AffineGapFlat.orbit_subset_iff_without_small_noise
