import Mathlib

namespace OptionPackingRank

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A blocking space cannot intersect more members of a direct-sum packing
nontrivially than its dimension. -/
theorem exists_disjoint_member {I : Type*} [Fintype I] (S : I → Submodule K V)
    (hS : iSupIndep S) (P : Submodule K V) (hbig : finrank K P < Fintype.card I) :
    ∃ i, Disjoint (S i) P := by
  classical
  by_contra none
  push Not at none
  have hit (i : I) : ∃ v : V, v ∈ S i ∧ v ∈ P ∧ v ≠ 0 := by
    obtain ⟨v, hv, hne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (show S i ⊓ P ≠ ⊥ from fun h => none i (disjoint_iff.mpr h))
    exact ⟨v, hv.1, hv.2, hne⟩
  choose v hv hp hne using hit
  let w (i : I) : P := ⟨v i, hp i⟩
  have lind : LinearIndependent K v := hS.linearIndependent S hv hne
  have lindP : LinearIndependent K w := lind.of_comp P.subtype
  exact (not_lt_of_ge lindP.fintype_card_le_finrank) hbig

/-- Quotienting by the coupling constraints can increase the dimension of
the intersection by at most the coupling rank. -/
theorem projected_intersection_rank (P E A : Submodule K V) :
    finrank K (P.map A.mkQ ⊓ E.map A.mkQ : Submodule K (V ⧸ A)) ≤
      finrank K (P ⊓ E : Submodule K V) + finrank K A := by
  rw [Submodule.map_inf_eq_map_inf_comap, Submodule.comap_map_mkQ]
  let T := P ⊓ (A ⊔ E)
  change finrank K (T.map A.mkQ) ≤ _
  apply (Submodule.finrank_map_le _ _).trans
  have hTI : T ⊓ E = P ⊓ E := by
    refine le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right) ?_
    exact le_inf (le_inf inf_le_left (inf_le_right.trans le_sup_right)) inf_le_right
  have hTS : T ⊔ E ≤ A ⊔ E := sup_le inf_le_right le_sup_right
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq T E
  rw [hTI] at hgrass
  have hsup := (Submodule.finrank_mono hTS).trans (Submodule.finrank_add_le_finrank_add_finrank A E)
  omega

/-- If the paid query space hits an option's normals, the option loses rank
after the queries are fixed. -/
theorem rank_drops_after_queries (S H : Submodule K V) (hit : ¬ Disjoint S H) :
    finrank K (S.map H.mkQ) < finrank K S := by
  let f : S →ₗ[K] (V ⧸ H) := H.mkQ.comp S.subtype
  have hRange : LinearMap.range f = S.map H.mkQ := by
    change LinearMap.range (H.mkQ.comp S.subtype) = S.map H.mkQ
    rw [LinearMap.range_comp, Submodule.range_subtype]
  obtain ⟨v, hv, hne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (show S ⊓ H ≠ ⊥ from fun h => hit (disjoint_iff.mpr h))
  have hv0 : f ⟨v, hv.1⟩ = 0 := by
    change H.mkQ v = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact hv.2
  have ker_rank : 0 < finrank K (LinearMap.ker f) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨⟨v, hv.1⟩, hv0⟩, ?_⟩
    intro hz
    apply hne
    exact congrArg (fun k : LinearMap.ker f => k.val.val) hz
  have hdim := f.finrank_range_add_finrank_ker
  rw [hRange] at hdim
  omega

/-- An option supported on the endpoint space can avoid the earlier
requirements after quotienting by the coupling constraints. -/
theorem exists_disjoint_after_quotient {I : Type*} [Fintype I]
    (P E A : Submodule K V) (S : I → Submodule K (V ⧸ A))
    (hS : iSupIndep S) (hE : ∀ i, S i ≤ E.map A.mkQ)
    (hbig : finrank K (P ⊓ E : Submodule K V) + finrank K A < Fintype.card I) :
    ∃ i, Disjoint (S i) (P.map A.mkQ) := by
  obtain ⟨i, hi⟩ := exists_disjoint_member S hS (P.map A.mkQ ⊓ E.map A.mkQ)
    ((projected_intersection_rank P E A).trans_lt hbig)
  have hSub : S i ⊓ P.map A.mkQ ≤ S i ⊓ (P.map A.mkQ ⊓ E.map A.mkQ) :=
    le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hE i)))
  exact ⟨i, disjoint_iff.mpr (bot_unique (hSub.trans (disjoint_iff.mp hi).le))⟩

end OptionPackingRank

#print axioms OptionPackingRank.exists_disjoint_member
#print axioms OptionPackingRank.projected_intersection_rank
#print axioms OptionPackingRank.rank_drops_after_queries
#print axioms OptionPackingRank.exists_disjoint_after_quotient
