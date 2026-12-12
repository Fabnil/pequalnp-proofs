import Mathlib

namespace OG.Sa3508e6a9782c29a863d8af55a1c88b2_aux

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

end OG.Sa3508e6a9782c29a863d8af55a1c88b2_aux

theorem OG.Sa3508e6a9782c29a863d8af55a1c88b2 :
    ∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [Fintype I] (P E A : Submodule K V) (S : I → Submodule K (V ⧸ A)),
      iSupIndep S → (∀ i, S i ≤ E.map A.mkQ) →
      Module.finrank K (P ⊓ E : Submodule K V) + Module.finrank K A < Fintype.card I →
      ∃ i, Disjoint (S i) (P.map A.mkQ) := by
  intro K V I fieldK addV moduleV finiteDimV finiteI P E A S hS hE hbig
  obtain ⟨i, hi⟩ := OG.Sa3508e6a9782c29a863d8af55a1c88b2_aux.exists_disjoint_member S hS (P.map A.mkQ ⊓ E.map A.mkQ)
    ((OG.Sa3508e6a9782c29a863d8af55a1c88b2_aux.projected_intersection_rank P E A).trans_lt hbig)
  have hSub : S i ⊓ P.map A.mkQ ≤ S i ⊓ (P.map A.mkQ ⊓ E.map A.mkQ) :=
    le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hE i)))
  exact ⟨i, disjoint_iff.mpr (bot_unique (hSub.trans (disjoint_iff.mp hi).le))⟩
