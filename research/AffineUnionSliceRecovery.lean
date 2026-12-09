import Mathlib

namespace PNP.AffineUnionSliceRecovery

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- Parallel translation by a common direction extends a covered slice. -/
theorem covers_sup_slice {ι : Type*} (parts : ι → AffineSubspace F P)
    (U N : Submodule F V) (y : P) (common : ∀ i, N ≤ (parts i).direction)
    (covers : ∀ u ∈ U, ∃ i, u +ᵥ y ∈ parts i) :
    ∀ w ∈ U ⊔ N, ∃ i, w +ᵥ y ∈ parts i := by
  intro w hw
  obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨i, hi⟩ := covers u hu
  refine ⟨i, ?_⟩
  simpa only [← add_vadd, add_comm n u] using
    (parts i).vadd_mem_of_mem_direction (common i hn) hi

/-- A sample-maximal affine space containing the small set of directions also
contains every sample belonging to the larger slice through its base point. -/
theorem sample_mem_of_parallel_test (S samples : Set P) (C : AffineSubspace F P)
    (b : P) (hb : b ∈ C) (contained : (C : Set P) ⊆ S) (U M : Submodule F V)
    (directions : U ≤ C.direction)
    (transfer : ∀ y : P, (∀ u ∈ U, u +ᵥ y ∈ S) → ∀ m ∈ M, m +ᵥ y ∈ S)
    (maximal : ∀ (D : AffineSubspace F P), C ≤ D → (D : Set P) ⊆ S →
      ∀ p ∈ samples, p ∈ D → p ∈ C) :
    ∀ p ∈ samples, p -ᵥ b ∈ M → p ∈ C := by
  let D := AffineSubspace.mk' b (C.direction ⊔ M)
  have grows : C ≤ D := by
    intro x hx
    exact AffineSubspace.mem_mk'.mpr (Submodule.mem_sup_left (C.vsub_mem_direction hx hb))
  have safe : (D : Set P) ⊆ S := by
    intro x hx
    obtain ⟨v, hv, m, hm, hsum⟩ := Submodule.mem_sup.mp (AffineSubspace.mem_mk'.mp hx)
    have middle : v +ᵥ b ∈ C := C.vadd_mem_of_mem_direction hv hb
    have covered : ∀ u ∈ U, u +ᵥ (v +ᵥ b) ∈ S := fun u hu =>
      contained (C.vadd_mem_of_mem_direction (directions hu) middle)
    simpa only [← add_vadd, add_comm m v, hsum, vsub_vadd] using
      transfer (v +ᵥ b) covered m hm
  intro p hp hpb
  exact maximal D grows safe p hp (AffineSubspace.mem_mk'.mpr (Submodule.mem_sup_right hpb))

private theorem exists_form_separating_point (A : AffineSubspace F P) (z : P) (hz : z ∉ A) :
    ∃ f : V →ₗ[F] F, ∀ a ∈ A, f (a -ᵥ z) ≠ 0 := by
  classical
  by_cases nonempty : (A : Set P).Nonempty
  · obtain ⟨a, ha⟩ := nonempty
    have outside : a -ᵥ z ∉ A.direction :=
      fun h => hz ((AffineSubspace.vsub_left_mem_direction_iff_mem ha z).mp h)
    obtain ⟨f, fne, fzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    refine ⟨f, fun y hy => ?_⟩
    have fy : f (y -ᵥ a) = 0 := by
      have hm : f (y -ᵥ a) ∈ A.direction.map f :=
        Submodule.mem_map_of_mem (AffineSubspace.vsub_mem_direction hy ha)
      rw [fzero] at hm
      exact (Submodule.mem_bot F).mp hm
    rw [← vsub_add_vsub_cancel y a z, map_add, fy, zero_add]
    exact fne
  · exact ⟨0, fun x hx => (nonempty ⟨x, hx⟩).elim⟩

/-- A point outside a family of affine spaces belongs to a parallel flat
avoiding all members, of codimension at most the size of the family. -/
theorem exists_parallel_gap [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    (parts : ι → AffineSubspace F P) (U : Submodule F V) (z : P)
    (outside : ∀ i, z ∉ parts i) :
    ∃ W : Submodule F U,
      Module.finrank F U ≤ Module.finrank F W + Fintype.card ι ∧
      ∀ u ∈ W, ∀ i, (u : V) +ᵥ z ∉ parts i := by
  classical
  choose form separated using fun i => exists_form_separating_point (parts i) z (outside i)
  let test : U →ₗ[F] (ι → F) := LinearMap.pi fun i => (form i).comp U.subtype
  refine ⟨test.ker, ?_, ?_⟩
  · have bound : Module.finrank F test.range ≤ Fintype.card ι := by
      calc
        _ ≤ Module.finrank F (ι → F) := test.range.finrank_le
        _ = _ := Module.finrank_fintype_fun_eq_card F
    have rankNullity := test.finrank_range_add_finrank_ker
    omega
  · intro u hu i hmember
    have atI := congrFun (LinearMap.mem_ker.mp hu) i
    apply separated i _ hmember
    simpa [test] using atI

/-- Any covered slice is already covered by the parts whose intersection
directions have codimension below the number of available parts. -/
theorem covered_by_near [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    (parts : ι → AffineSubspace F P) (U : Submodule F V) (y : P) (k : ℕ)
    (cardBound : Fintype.card ι ≤ k)
    (covers : ∀ u ∈ U, ∃ i, u +ᵥ y ∈ parts i) :
    ∀ u ∈ U, ∃ i, Module.finrank F U <
      Module.finrank F ((parts i).direction.comap U.subtype) + k ∧ u +ᵥ y ∈ parts i := by
  classical
  let coverBy (I : Finset ι) := ∀ u ∈ U, ∃ i ∈ I, u +ᵥ y ∈ parts i
  have nonempty : {I : Finset ι | coverBy I}.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := covers u hu
    exact ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨I, hI, minimal⟩ := Set.exists_min_image {I : Finset ι | coverBy I}
    Finset.card (Set.toFinite _) nonempty
  have size : I.card ≤ k :=
    (Finset.card_le_card (Finset.subset_univ I)).trans (by simpa using cardBound)
  have near (i : ι) (hi : i ∈ I) : Module.finrank F U <
      Module.finrank F ((parts i).direction.comap U.subtype) + k := by
    have missing : ¬ coverBy (I.erase i) := fun cover =>
      (Finset.card_erase_lt_of_mem hi).not_ge (minimal _ cover)
    change ¬ (∀ u ∈ U, ∃ j ∈ I.erase i, u +ᵥ y ∈ parts j) at missing
    push Not at missing
    obtain ⟨u, hu, privatePoint⟩ := missing
    have inI : u +ᵥ y ∈ parts i := by
      obtain ⟨j, hj, hmem⟩ := hI u hu
      by_cases equal : j = i
      · simpa [equal] using hmem
      · exact (privatePoint j (Finset.mem_erase.mpr ⟨equal, hj⟩) hmem).elim
    let others : (↥(I.erase i)) → AffineSubspace F P := fun j => parts j
    obtain ⟨W, gapBound, avoids⟩ := exists_parallel_gap others U (u +ᵥ y)
      (fun j => privatePoint j j.property)
    have spread (w : W) : ((w : U) : V) +ᵥ (u +ᵥ y) ∈ parts i := by
      obtain ⟨j, hj, hmem⟩ := hI (((w : U) : V) + u) (U.add_mem (w : U).property hu)
      rw [add_vadd] at hmem
      by_cases equal : j = i
      · simpa [equal] using hmem
      · exact (avoids (w : U) w.property ⟨j, Finset.mem_erase.mpr ⟨equal, hj⟩⟩ hmem).elim
    let D := (parts i).direction.comap U.subtype
    let incl : W →ₗ[F] D := W.subtype.codRestrict D fun w => by
      change ((w : U) : V) ∈ (parts i).direction
      simpa using (parts i).vsub_mem_direction (spread w) inI
    have injective : Function.Injective incl := fun _ _ equal =>
      Subtype.ext (congrArg (fun v : D => (v : U)) equal)
    have rank := LinearMap.finrank_le_finrank_of_injective injective
    have gap : Module.finrank F U ≤ Module.finrank F W + (I.card - 1) := by
      simpa only [Fintype.card_coe, Finset.card_erase_of_mem hi] using gapBound
    have positive : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    change Module.finrank F U < Module.finrank F D + k
    omega
  intro u hu
  obtain ⟨i, hi, hmem⟩ := hI u hu
  exact ⟨i, near i hi, hmem⟩

/-- Directional information for the parts of small codimension on the trial
slice suffices to transfer its containment to the larger slice. -/
theorem transfer_covered_slice [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    (parts : ι → AffineSubspace F P) (U N M : Submodule F V) (y : P) (k : ℕ)
    (cardBound : Fintype.card ι ≤ k) (larger : M ≤ U ⊔ N)
    (common : ∀ i, Module.finrank F U <
      Module.finrank F ((parts i).direction.comap U.subtype) + k → N ≤ (parts i).direction)
    (covers : ∀ u ∈ U, ∃ i, u +ᵥ y ∈ parts i) :
    ∀ m ∈ M, ∃ i, m +ᵥ y ∈ parts i := by
  let near := {i : ι // Module.finrank F U <
    Module.finrank F ((parts i).direction.comap U.subtype) + k}
  let nearParts : near → AffineSubspace F P := fun i => parts i
  have nearCover : ∀ u ∈ U, ∃ i, u +ᵥ y ∈ nearParts i := by
    intro u hu
    obtain ⟨i, rank, hmem⟩ := covered_by_near parts U y k cardBound covers u hu
    exact ⟨⟨i, rank⟩, hmem⟩
  intro m hm
  obtain ⟨i, hi⟩ := covers_sup_slice nearParts U N y (fun i => common _ i.property)
    nearCover m (larger hm)
  exact ⟨i, hi⟩

/-- A translated slice of an affine part has at most as many points as the
intersection of its directions with the slice directions. -/
theorem card_slice_le_pow [Fintype F] [Fintype V] (A : AffineSubspace F P)
    (U : Submodule F V) (y : P) (fiber : Finset U)
    (membership : ∀ u : U, u ∈ fiber ↔ (u : V) +ᵥ y ∈ A) :
    fiber.card ≤ Fintype.card F ^ Module.finrank F (A.direction.comap U.subtype) := by
  classical
  by_cases h : fiber.Nonempty
  · obtain ⟨u₀, hu₀⟩ := h
    let D := A.direction.comap U.subtype
    let image : (↥fiber) → D := fun u => ⟨(u : U) - u₀, by
      change ((u : U) : V) - (u₀ : V) ∈ A.direction
      simpa using A.vsub_mem_direction (membership _ |>.mp u.property) (membership _ |>.mp hu₀)⟩
    have injective : Function.Injective image := by
      intro u v huv
      apply Subtype.ext
      exact sub_left_injective (congrArg (fun d : D => (d : U)) huv)
    let _ : Fintype D := Fintype.ofFinite _
    simpa only [Fintype.card_coe, Module.card_eq_pow_finrank (K := F) (V := D)] using
      Fintype.card_le_of_injective image injective
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

/-- If the far pieces collectively have fewer points than the minimum gap
left by the near pieces, a covered slice is covered by the near pieces. -/
theorem covered_by_near_of_far_finrank [Fintype F] [Fintype V] [FiniteDimensional F V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (near : ι → AffineSubspace F P)
    (far : κ → AffineSubspace F P) (U : Submodule F V) (y : P) (r : ℕ)
    (bound : ∀ j, Module.finrank F ((far j).direction.comap U.subtype) + r ≤
      Module.finrank F U)
    (budget : Fintype.card κ * Fintype.card F ^ (Module.finrank F U - r) <
      Fintype.card F ^ (Module.finrank F U - Fintype.card ι))
    (covers : ∀ u ∈ U, (∃ i, u +ᵥ y ∈ near i) ∨ (∃ j, u +ᵥ y ∈ far j)) :
    ∀ u ∈ U, ∃ i, u +ᵥ y ∈ near i := by
  classical
  let _ : Fintype U := Fintype.ofFinite _
  let fibers : κ → Finset U := fun j => Finset.univ.filter fun u : U => (u : V) +ᵥ y ∈ far j
  let total : Finset U := Finset.univ.biUnion fibers
  have limit : total.card ≤ Fintype.card κ * Fintype.card F ^ (Module.finrank F U - r) := by
    have fiberBound (j : κ) : (fibers j).card ≤
        Fintype.card F ^ (Module.finrank F U - r) := by
      have member (u : U) : u ∈ fibers j ↔ (u : V) +ᵥ y ∈ far j := by simp [fibers]
      exact (card_slice_le_pow (far j) U y (fibers j) member).trans
        (Nat.pow_le_pow_right Fintype.card_pos (by have := bound j; omega))
    simpa [total] using Finset.card_biUnion_le_card_mul Finset.univ fibers
      (Fintype.card F ^ (Module.finrank F U - r)) (fun j _ => fiberBound j)
  intro u hu
  by_contra o
  let u₀ : U := ⟨u, hu⟩
  obtain ⟨W, rank, avoids⟩ := exists_parallel_gap near U (u +ᵥ y) (by simpa using o)
  let _ : Fintype W := Fintype.ofFinite _
  have push (w : W) : u₀ + (w : U) ∈ total := by
    have cover := covers ((u₀ + (w : U) : U) : V) (u₀ + (w : U)).property
    rcases cover with ⟨i, hi⟩ | ⟨j, hj⟩
    · have avoid := avoids (w : U) w.property i
      exact (avoid (by simpa only [Submodule.coe_add, ← add_vadd, add_comm (w : V) u] using hi)).elim
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let image : W → (↥total) := fun w => ⟨u₀ + (w : U), push w⟩
  have injective : Function.Injective image := by
    intro w z hwz
    apply Subtype.ext
    exact add_left_cancel (congrArg (fun v : ↥total => (v : U)) hwz)
  have minGap : Fintype.card F ^ (Module.finrank F U - Fintype.card ι) ≤ total.card :=
    calc
      _ ≤ Fintype.card F ^ Module.finrank F W :=
        Nat.pow_le_pow_right Fintype.card_pos (by omega)
      _ = Fintype.card W := (Module.card_eq_pow_finrank (K := F)).symm
      _ ≤ total.card := by simpa using Fintype.card_le_of_injective image injective
  exact (budget.trans_le minGap).not_ge limit

end PNP.AffineUnionSliceRecovery

#print axioms PNP.AffineUnionSliceRecovery.covers_sup_slice
#print axioms PNP.AffineUnionSliceRecovery.sample_mem_of_parallel_test
#print axioms PNP.AffineUnionSliceRecovery.exists_parallel_gap
#print axioms PNP.AffineUnionSliceRecovery.covered_by_near
#print axioms PNP.AffineUnionSliceRecovery.transfer_covered_slice
#print axioms PNP.AffineUnionSliceRecovery.card_slice_le_pow
#print axioms PNP.AffineUnionSliceRecovery.covered_by_near_of_far_finrank
