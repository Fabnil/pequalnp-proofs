import Mathlib

namespace PEqualNP.Research.OpaqueHoleRecovery

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- An enlarged coset that escapes the covering holes has strictly larger
image modulo any common translation space of those holes. -/
theorem quotient_image_lt_of_coset_escape {I : Type*} (holes : I → AffineSubspace F P)
    (W : Submodule F V) (stable : ∀ i, W ≤ (holes i).direction)
    {R R' : Submodule F V} (grow : R ≤ R') (x : P)
    (covered : ∀ r ∈ R, ∃ i, r +ᵥ x ∈ holes i)
    (escaped : ∃ r ∈ R', ∀ i, r +ᵥ x ∉ holes i) :
    R.map W.mkQ < R'.map W.mkQ := by
  apply lt_of_le_of_ne (Submodule.map_mono grow)
  intro imagesEq
  obtain ⟨r, hr, outside⟩ := escaped
  have shifted : W.mkQ r ∈ R'.map W.mkQ := Submodule.mem_map_of_mem hr
  rw [← imagesEq] at shifted
  obtain ⟨s, hs, same⟩ := Submodule.mem_map.mp shifted
  have difference : r - s ∈ W := by
    rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, same, sub_self]
  obtain ⟨i, hi⟩ := covered s hs
  have translated := AffineSubspace.vadd_mem_of_mem_direction (stable i difference) hi
  rw [← add_vadd, sub_add_cancel] at translated
  exact outside i translated

omit [AddTorsor V P] in
/-- The rank of the joint quotient image is bounded by the sum of the ranks
of the individual quotient images. -/
theorem finrank_joint_quotient_le_sum {I : Type*} [Fintype I] [FiniteDimensional F V]
    (R : Submodule F V) (D : I → Submodule F V) :
    Module.finrank F (R.map (⨅ i, D i).mkQ) ≤
      ∑ i, Module.finrank F (R.map (D i).mkQ) := by
  let coordinate (i : I) : R →ₗ[F] V ⧸ D i := (D i).mkQ.comp R.subtype
  let packed : R →ₗ[F] (∀ i, (coordinate i).range) :=
    LinearMap.pi (fun i => (coordinate i).codRestrict _ (fun v => ⟨v, rfl⟩))
  let joint : R →ₗ[F] V ⧸ (⨅ i, D i) := (⨅ i, D i).mkQ.comp R.subtype
  have kerEq : joint.ker = packed.ker := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (⨅ i, D i).mkQ (v : V) = 0 ↔ packed v = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
    constructor
    · intro member
      apply funext
      intro i
      apply Subtype.ext
      change (D i).mkQ (v : V) = 0
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using member i
    · intro zero i
      have eq := congrArg Subtype.val (congrFun zero i)
      change (D i).mkQ (v : V) = 0 at eq
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using eq
  have rankJoint := joint.finrank_range_add_finrank_ker
  have rankPacked := packed.finrank_range_add_finrank_ker
  rw [kerEq] at rankJoint
  calc
    _ = Module.finrank F joint.range := by
      change _ = Module.finrank F ((⨅ i, D i).mkQ.comp R.subtype).range
      rw [LinearMap.range_comp, Submodule.range_subtype]
    _ = Module.finrank F packed.range := by omega
    _ ≤ Module.finrank F (∀ i, (coordinate i).range) := packed.range.finrank_le
    _ = ∑ i, Module.finrank F (R.map (D i).mkQ) := by
      rw [Module.finrank_pi_fintype]
      apply Finset.sum_congr rfl
      intro i _
      change Module.finrank F ((D i).mkQ.comp R.subtype).range = _
      rw [LinearMap.range_comp, Submodule.range_subtype]

end PEqualNP.Research.OpaqueHoleRecovery

#print axioms PEqualNP.Research.OpaqueHoleRecovery.quotient_image_lt_of_coset_escape
#print axioms PEqualNP.Research.OpaqueHoleRecovery.finrank_joint_quotient_le_sum
