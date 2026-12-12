import Mathlib

namespace PEqualNP.OrderedSeedCover

theorem exists_group_subset_of_small_outside {α : Type*} [DecidableEq α]
    (groups : Finset (Finset α)) (row bucket : Finset α)
    (inside : ∀ g ∈ groups, g ⊆ row)
    (disjoint : ∀ g ∈ groups, ∀ h ∈ groups, g ≠ h → Disjoint g h)
    (few : (row \ bucket).card < groups.card) : ∃ g ∈ groups, g ⊆ bucket := by
  classical
  by_contra failed
  have witness (g : {x // x ∈ groups}) : ∃ x, x ∈ g.val ∧ x ∉ bucket := by
    have missing : ¬ g.val ⊆ bucket := fun yes => failed ⟨g.val, g.property, yes⟩
    exact Finset.not_subset.mp missing
  let element (g : {x // x ∈ groups}) := (witness g).choose
  have inGroup (g : {x // x ∈ groups}) : element g ∈ g.val := (witness g).choose_spec.1
  let encode (g : {x // x ∈ groups}) : {y // y ∈ row \ bucket} :=
    ⟨element g, Finset.mem_sdiff.mpr ⟨inside _ g.property (inGroup g), (witness g).choose_spec.2⟩⟩
  have injective : Function.Injective encode := by
    intro g h equal
    apply Subtype.ext
    by_contra diff
    have same : element g = element h := congrArg Subtype.val equal
    exact Finset.disjoint_left.mp (disjoint _ g.property _ h.property diff)
      (inGroup g) (same ▸ inGroup h)
  have sizes := Fintype.card_le_of_injective encode injective
  simp only [Fintype.card_coe] at sizes
  exact (not_le_of_gt few) sizes

theorem exists_affine_fiber_decoder {K : Type*} [Field K] {m n : ℕ}
    (map : (Fin m → K) →ₗ[K] (Fin n → K)) (onto : Function.Surjective map)
    (target : Fin n → K) :
    ∃ decode : (Fin (m - n) → K) → (Fin m → K),
      ∀ seed, map seed = target ↔ ∃ code, decode code = seed := by
  classical
  obtain ⟨base, baseValue⟩ := onto target
  have rank := LinearMap.finrank_range_add_finrank_ker map
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at rank
  have kerRank : Module.finrank K (LinearMap.ker map) = m - n := by omega
  let coord := (Module.finBasisOfFinrankEq K (LinearMap.ker map) kerRank).equivFun
  refine ⟨fun code => base + (coord.symm code).val, ?_⟩
  intro seed
  constructor
  · intro accepted
    have difference : seed - base ∈ LinearMap.ker map := by
      rw [LinearMap.mem_ker, map_sub, accepted, baseValue, sub_self]
    let delta : LinearMap.ker map := ⟨seed - base, difference⟩
    refine ⟨coord delta, ?_⟩
    change base + (coord.symm (coord delta)).val = seed
    rw [LinearEquiv.symm_apply_apply]
    change base + (seed - base) = seed
    abel
  · rintro ⟨code, rfl⟩
    change map (base + (coord.symm code).val) = target
    rw [map_add, baseValue, LinearMap.mem_ker.mp (coord.symm code).property, add_zero]

end PEqualNP.OrderedSeedCover

#print axioms PEqualNP.OrderedSeedCover.exists_group_subset_of_small_outside
#print axioms PEqualNP.OrderedSeedCover.exists_affine_fiber_decoder
