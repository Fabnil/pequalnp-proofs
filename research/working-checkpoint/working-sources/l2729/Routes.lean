namespace PEqualNP.Outside.L_lib_2729.Routes

open Base

variable {l r u : Nat}
variable {G F : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

theorem source (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) (i : Fin l) :
    inc F (src i) = 0 ∧ out F (src i) = if i ∈ S then 1 else 0 := by
  have hz : inc F (src i) = 0 := by
    rw [inc, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hm
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp hm
    exact (hB e (hF he)).1 i he'
  have eq := (hR (src i)).2.2
  rw [hz] at eq
  exact ⟨hz,by simpa [src,snk] using eq⟩

theorem sink (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) (j : Fin r) :
    out F (snk j) = 0 ∧ inc F (snk j) = if j ∈ T then 1 else 0 := by
  have hz : out F (snk j) = 0 := by
    rw [out, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hm
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp hm
    exact (hB e (hF he)).2 j he'
  have eq := (hR (snk j)).2.2
  rw [hz] at eq
  exact ⟨hz,by simpa [src,snk] using eq.symm⟩

theorem middle (hR : Route F S T) (i : Fin u) : inc F (mid i) = out F (mid i) := by
  simpa [src,snk,mid,eq_comm] using (hR (mid i)).2.2

noncomputable def internal (F : Finset (Edge l r u)) : Finset (Fin u) := by
  classical
  exact Finset.univ.filter (fun i => ∃ e ∈ F, e.1 = mid i)

theorem mem_internal (i : Fin u) : i ∈ internal F ↔ ∃ e ∈ F, e.1 = mid i := by
  classical
  simp [internal]

theorem out_one (hR : Route F S T) (v : V l r u) :
    out F v = 1 ↔ ∃ e ∈ F, e.1 = v := by
  rw [show out F v = 1 ↔ 0 < out F v by have := (hR v).2.1; omega]
  simp [out,Finset.card_pos,Finset.Nonempty]

theorem inc_one (hR : Route F S T) (v : V l r u) :
    inc F v = 1 ↔ ∃ e ∈ F, e.2 = v := by
  rw [show inc F v = 1 ↔ 0 < inc F v by have := (hR v).1; omega]
  simp [inc,Finset.card_pos,Finset.Nonempty]

theorem fst_injOn (hR : Route F S T) : Set.InjOn (Prod.fst : Edge l r u → V l r u) (↑F) := by
  intro a ha b hb he
  have hcard : (F.filter (fun e => e.1 = a.1)).card ≤ 1 := (hR a.1).2.1
  exact (Finset.card_le_one.mp hcard) a (Finset.mem_filter.mpr ⟨ha,rfl⟩)
    b (Finset.mem_filter.mpr ⟨hb,he.symm⟩)

theorem snd_injOn (hR : Route F S T) : Set.InjOn (Prod.snd : Edge l r u → V l r u) (↑F) := by
  intro a ha b hb he
  have hcard : (F.filter (fun e => e.2 = a.2)).card ≤ 1 := (hR a.2).1
  exact (Finset.card_le_one.mp hcard) a (Finset.mem_filter.mpr ⟨ha,rfl⟩)
    b (Finset.mem_filter.mpr ⟨hb,he.symm⟩)

theorem card_route (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) :
    F.card = S.card+(internal F).card := by
  classical
  have decomp : F.image Prod.fst = S.image src ∪ (internal F).image mid := by
    ext v
    rcases v with i | i | j
    · change src i ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← out_one hR, (source hB hF hR i).2]
      by_cases hi : i ∈ S <;> simp [src,mid,hi]
    · change mid i ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← mem_internal]
      simp [src,mid]
    · change snk j ∈ F.image Prod.fst ↔ _
      rw [Finset.mem_image, ← out_one hR, (sink hB hF hR j).1]
      simp [src,snk,mid]
  have hd : Disjoint (S.image (src (r:=r) (u:=u))) ((internal F).image mid) := by
    rw [Finset.disjoint_left]
    intro v h hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hs
    cases eq
  have hsrc : Function.Injective (@src l r u) := Sum.inl_injective
  have hmid : Function.Injective (@mid l r u) := Sum.inr_injective.comp Sum.inl_injective
  rw [← Finset.card_image_of_injOn (fst_injOn hR),decomp,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective S hsrc, Finset.card_image_of_injective (internal F) hmid]

end PEqualNP.Outside.L_lib_2729.Routes
