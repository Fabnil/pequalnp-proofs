namespace PEqualNP.Outside.L_lib_2729.Build

open Base
open Routes (internal)

noncomputable section

variable {l r u : Nat}
variable {G F : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

private def edgePart (hF : F ⊆ G) : Finset ↥G :=
  F.attach.map ⟨fun e => ⟨e.val, hF e.property⟩, by
    intro e f h
    exact Subtype.ext (congrArg (fun a : ↥G => a.val) h)⟩

private theorem mem_edgePart (hF : F ⊆ G) (e : ↥G) :
    e ∈ edgePart hF ↔ e.val ∈ F := by
  rw [edgePart, Finset.mem_map]
  constructor
  · rintro ⟨f, _, hf⟩
    have he : f.val = e.val := congrArg Subtype.val hf
    exact he ▸ f.property
  · intro he
    exact ⟨⟨e.val, he⟩, Finset.mem_attach .., Subtype.ext rfl⟩

private def hidden (hF : F ⊆ G) : Finset (Hid G) :=
  (Finset.univ : Finset Bool).product ((internal F).disjSum (edgePart hF))

private theorem card_hidden (hF : F ⊆ G) :
    (hidden hF).card = 2 * ((internal F).card + F.card) := by
  simp [hidden, Finset.card_product, Finset.card_disjSum, edgePart]

private theorem use_arc (hF : F ⊆ G) (b : Bool) (e : ↥G) :
    Use S T (hidden hF) (arc b e) ↔ e.val ∈ F := by
  simp [Use, arc, hidden, mem_edgePart]

private theorem use_mid (hF : F ⊆ G) (b : Bool) (i : Fin u) :
    Use S T (hidden hF) (lift b (mid i)) ↔ i ∈ internal F := by
  simp [Use, lift, mid, hidden]

private theorem use_of_out (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) {v : V l r u} (hv : ∃ e ∈ F, e.1 = v) :
    Use S T (hidden hF) (lift b v) := by
  have ho := (Routes.out_one hR v).mpr hv
  rcases v with i | i | j
  · change i ∈ S
    change out F (src i) = 1 at ho
    rw [(Routes.source hB hF hR i).2] at ho
    by_contra hi
    simp [hi] at ho
  · exact (use_mid hF b i).mpr ((Routes.mem_internal i).mpr hv)
  · change out F (snk j) = 1 at ho
    rw [(Routes.sink hB hF hR j).1] at ho
    contradiction

private theorem use_of_inc (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) {v : V l r u} (hv : ∃ e ∈ F, e.2 = v) :
    Use S T (hidden hF) (lift b v) := by
  have hi := (Routes.inc_one hR v).mpr hv
  rcases v with i | i | j
  · change inc F (src i) = 1 at hi
    rw [(Routes.source hB hF hR i).1] at hi
    contradiction
  · apply use_of_out hB hF hR b
    exact (Routes.out_one hR (mid i)).mp ((Routes.middle hR i).symm.trans hi)
  · change j ∈ T
    change inc F (snk j) = 1 at hi
    rw [(Routes.sink hB hF hR j).2] at hi
    by_contra hj
    simp [hj] at hi

private theorem use_finish (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) (e : ↥G) (he : e.val ∈ F) :
    Use S T (hidden hF) (finish b e) := by
  cases b with
  | false => exact use_of_inc hB hF hR false ⟨e.val, he, rfl⟩
  | true => exact use_of_out hB hF hR true ⟨e.val, he, rfl⟩

private def outSide (b : Bool) : V l r u → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr _) => true

private def tip (b : Bool) (e : Edge l r u) : V l r u :=
  if b then e.2 else e.1

private def forget : World G → Option (V l r u)
  | Sum.inl (Sum.inl i) => some (src i)
  | Sum.inl (Sum.inr j) => some (snk j)
  | Sum.inr (_, Sum.inl i) => some (mid i)
  | Sum.inr (_, Sum.inr _) => none

private theorem forget_lift (b : Bool) (v : V l r u) :
    forget (lift (G := G) b v) = some v := by
  rcases v with i | i | j <;> rfl

private theorem lift_eq_start (hB : Boundary G) (a : Bool) (v : V l r u)
    (b : Bool) (e : ↥G) :
    lift a v = start b e ↔ b = outSide a v ∧ tip b e.val = v := by
  have he : start b e = lift b (tip b e.val) := by cases b <;> rfl
  rw [he]
  constructor
  · intro h
    have hv : tip b e.val = v := Option.some.inj
      (by simpa only [forget_lift] using (congrArg forget h).symm)
    refine ⟨?_, hv⟩
    rw [hv] at h
    rcases v with i | i | j
    · cases b with
      | false => rfl
      | true => exact ((hB e.val e.property).1 i hv).elim
    · simpa [lift, outSide] using h.symm
    · cases b with
      | false => exact ((hB e.val e.property).2 j hv).elim
      | true => rfl
  · rintro ⟨rfl, hv⟩
    rw [hv]
    rcases v with i | i | j <;> rfl

private theorem exists_tip (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (b : Bool) (v : V l r u) (hv : Use S T (hidden hF) (lift b v)) :
    ∃ e ∈ F, tip (outSide b v) e = v := by
  rcases v with i | i | j
  · have hi : i ∈ S := hv
    apply (Routes.out_one hR (src i)).mp
    rw [(Routes.source hB hF hR i).2]
    simp [hi]
  · have hi := (Routes.mem_internal i).mp ((use_mid hF b i).mp hv)
    cases b with
    | false => exact hi
    | true =>
      apply (Routes.inc_one hR (mid i)).mp
      rw [Routes.middle hR i]
      exact (Routes.out_one hR (mid i)).mpr hi
  · have hj : j ∈ T := hv
    apply (Routes.inc_one hR (snk j)).mp
    rw [(Routes.sink hB hF hR j).2]
    simp [hj]

private theorem tip_injOn (hR : Route F S T) (b : Bool) :
    Set.InjOn (tip b) (F : Set (Edge l r u)) := by
  cases b with
  | false => exact Routes.fst_injOn hR
  | true => exact Routes.snd_injOn hR

private theorem world_cases (w : World G) :
    (∃ b v, w = lift b v) ∨ (∃ b e, w = arc b e) := by
  rcases w with (i | j) | ⟨b, i | e⟩
  · exact Or.inl ⟨false, src i, rfl⟩
  · exact Or.inl ⟨false, snk j, rfl⟩
  · exact Or.inl ⟨b, mid i, rfl⟩
  · exact Or.inr ⟨b, e, rfl⟩

private theorem unique_next (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (w : World G) (hw : Use S T (hidden hF) w) :
    ∃! w', Use S T (hidden hF) w' ∧ Adj w w' := by
  rcases world_cases w with ⟨b, v, rfl⟩ | ⟨b, e, rfl⟩
  · obtain ⟨e, he, htip⟩ := exists_tip hB hF hR b v hw
    let f : ↥G := ⟨e, hF he⟩
    refine ⟨arc (outSide b v) f,
      ⟨(use_arc hF _ _).mpr he, Or.inl ⟨outSide b v, f, ?_, rfl⟩⟩, ?_⟩
    · exact (lift_eq_start hB b v _ f).mpr ⟨rfl, htip⟩
    · intro w' h
      rcases h.2 with ⟨a, g, hvg, rfl⟩ | ⟨a, g, hvg, _⟩
      · obtain ⟨rfl, hg⟩ := (lift_eq_start hB b v a g).mp hvg
        have hgF := (use_arc hF _ _).mp h.1
        have hg' : g = f := Subtype.ext (tip_injOn hR _ hgF he (hg.trans htip.symm))
        rw [hg']
      · exact (lift_ne_arc b a v g hvg).elim
  · have he := (use_arc hF b e).mp hw
    refine ⟨finish b e, ⟨use_finish hB hF hR b e he, Or.inr ⟨b, e, rfl, rfl⟩⟩, ?_⟩
    intro w' h
    rcases h.2 with ⟨a, f, hef, _⟩ | ⟨a, f, hef, rfl⟩
    · have hs : start a f = lift a (tip a f.val) := by cases a <;> rfl
      rw [hs] at hef
      exact (lift_ne_arc a b _ e hef.symm).elim
    · obtain ⟨rfl, rfl⟩ := arc_eq hef
      rfl

private def flip : World G → World G
  | Sum.inl p => Sum.inl p
  | Sum.inr (b, h) => Sum.inr (!b, h)

private theorem flip_flip (w : World G) : flip (flip w) = w := by
  rcases w with p | ⟨b, h⟩
  · rfl
  · simp [flip]

private theorem flip_lift (b : Bool) (v : V l r u) :
    flip (lift (G := G) b v) = lift (!b) v := by
  rcases v with i | i | j <;> rfl

private theorem flip_arc (b : Bool) (e : ↥G) : flip (arc b e) = arc (!b) e := rfl

private theorem flip_start (b : Bool) (e : ↥G) :
    flip (start b e) = finish (!b) e := by
  cases b <;> simp [start, finish, flip_lift]

private theorem flip_finish (b : Bool) (e : ↥G) :
    flip (finish b e) = start (!b) e := by
  cases b <;> simp [start, finish, flip_lift]

private theorem flip_use (hF : F ⊆ G) (w : World G) :
    Use S T (hidden hF) (flip w) ↔ Use S T (hidden hF) w := by
  rcases w with p | ⟨b, x⟩
  · rfl
  · simp [flip, Use, hidden]

private theorem flip_adj {v w : World G} (h : Adj v w) : Adj (flip w) (flip v) := by
  rcases h with ⟨b, e, rfl, rfl⟩ | ⟨b, e, rfl, rfl⟩
  · exact Or.inr ⟨!b, e, flip_arc b e, flip_start b e⟩
  · exact Or.inl ⟨!b, e, flip_finish b e, flip_arc b e⟩

private theorem unique_prev (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T)
    (w : World G) (hw : Use S T (hidden hF) w) :
    ∃! w', Use S T (hidden hF) w' ∧ Adj w' w := by
  obtain ⟨s, hs, hu⟩ := unique_next hB hF hR (flip w) ((flip_use hF w).mpr hw)
  refine ⟨flip s, ⟨(flip_use hF s).mpr hs.1, ?_⟩, ?_⟩
  · simpa only [flip_flip] using flip_adj hs.2
  · intro y hy
    have he : flip y = s := hu _ ⟨(flip_use hF y).mpr hy.1, flip_adj hy.2⟩
    simpa only [flip_flip] using congrArg flip he

theorem witness (hB : Boundary G) (hF : F ⊆ G) (hR : Route F S T) {b : Nat}
    (hbudget : 4 * F.card ≤ b + 2 * S.card) :
    ∃ H : Finset (Hid G), H.card ≤ b ∧ ∃ π, Det.Good (Use S T H) Adj π := by
  refine ⟨hidden hF, ?_, Det.exists_good_of_unique (unique_next hB hF hR) (unique_prev hB hF hR)⟩
  rw [card_hidden]
  have hc := Routes.card_route hB hF hR
  omega

end

end PEqualNP.Outside.L_lib_2729.Build
