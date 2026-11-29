import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2729.Extract

open PEqualNP.Outside.L_lib_2729.Base

variable {l r u : Nat} {G : Finset (Edge l r u)}
variable {S : Finset (Fin l)} {T : Finset (Fin r)} {H : Finset (Hid G)}
variable {π : Equiv.Perm (World G)}

private noncomputable def picked (H : Finset (Hid G)) (b : Bool) : Finset (↥G) := by
  classical
  exact Finset.univ.filter (fun e => (b, Sum.inr e) ∈ H)

private theorem mem_picked {b : Bool} {e : ↥G} :
    e ∈ picked H b ↔ (b, Sum.inr e) ∈ H := by
  classical
  simp [picked]

private noncomputable def edges (H : Finset (Hid G)) (b : Bool) : Finset (Edge l r u) :=
  (picked H b).image Subtype.val

private theorem mem_edges {b : Bool} {e : Edge l r u} :
    e ∈ edges H b ↔ ∃ p ∈ picked H b, (p : Edge l r u) = e := Finset.mem_image

private theorem subset_graph (b : Bool) : edges H b ⊆ G := by
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_edges.mp he
  exact p.property

private theorem start_ne_arc {b c : Bool} (e f : ↥G) : start b e ≠ arc c f := by
  cases b
  · exact lift_ne_arc false c e.val.1 f
  · exact lift_ne_arc true c e.val.2 f

private theorem finish_ne_arc {b c : Bool} (e f : ↥G) : finish b e ≠ arc c f := by
  cases b
  · exact lift_ne_arc false c e.val.2 f
  · exact lift_ne_arc true c e.val.1 f

private theorem trace (h : Det.Good (Use S T H) Adj π) {b : Bool} {e : ↥G}
    (he : e ∈ picked H b) :
    π (start b e) = arc b e ∧ π (arc b e) = finish b e ∧
      Use S T H (start b e) ∧ Use S T H (finish b e) := by
  have used : Use S T H (arc b e) := mem_picked.mp he
  have toFinish : π (arc b e) = finish b e := by
    rcases (h (arc b e)).1 used with ⟨c,f,hv,_⟩ | ⟨c,f,hv,hw⟩
    · exact (start_ne_arc f e hv.symm).elim
    · obtain ⟨rfl,rfl⟩ := arc_eq hv
      exact hw
  obtain ⟨w, hw⟩ := π.surjective (arc b e)
  have usedW : Use S T H w := (Det.preserves h w).mp (hw.symm ▸ used)
  have adjW := (h w).1 usedW
  rw [hw] at adjW
  rcases adjW with ⟨c,f,hv,ha⟩ | ⟨c,f,_,ha⟩
  · obtain ⟨rfl,rfl⟩ := arc_eq ha
    exact ⟨by simpa only [hv] using hw,toFinish,by simpa only [hv] using usedW,
      toFinish ▸ (Det.preserves h (arc b e)).mpr used⟩
  · exact (finish_ne_arc f e ha.symm).elim

private theorem endpoints (h : Det.Good (Use S T H) Adj π) {b : Bool} {e : ↥G}
    (he : e ∈ picked H b) : Use S T H (lift b e.val.1) ∧ Use S T H (lift b e.val.2) := by
  have hpair := (trace h he).2.2
  cases b
  · exact hpair
  · exact hpair.symm

private theorem unique_endpoint (h : Det.Good (Use S T H) Adj π) {b : Bool}
    {e f : ↥G} (he : e ∈ picked H b) (hf : f ∈ picked H b)
    (same : e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) : e = f := by
  obtain ⟨hstart,hfinish,_,_⟩ := trace h he
  obtain ⟨fstart,ffinish,_,_⟩ := trace h hf
  have byStart (eq : start b e = start b f) : e = f :=
    (arc_eq (hstart.symm.trans ((congrArg π eq).trans fstart))).2
  have byFinish (eq : finish b e = finish b f) : e = f :=
    (arc_eq (π.injective (hfinish.trans (eq.trans ffinish.symm)))).2
  cases b <;> rcases same with heq | heq
  · exact byStart (congrArg (lift false) heq)
  · exact byFinish (congrArg (lift false) heq)
  · exact byFinish (congrArg (lift true) heq)
  · exact byStart (congrArg (lift true) heq)

private theorem find_start (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u)
    (hu : Use S T H (lift b v)) :
    ∃ (c : Bool) (e : ↥G), e ∈ picked H c ∧ lift (G := G) b v = start c e := by
  rcases (h (lift b v)).1 hu with ⟨c,e,hs,ha⟩ | ⟨c,e,hs,_⟩
  · have used := (Det.preserves h (lift b v)).mpr hu
    rw [ha] at used
    exact ⟨c,e,mem_picked.mpr used,hs⟩
  · exact (lift_ne_arc b c v e hs).elim

private theorem find_finish (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u)
    (hu : Use S T H (lift b v)) :
    ∃ (c : Bool) (e : ↥G), e ∈ picked H c ∧ lift (G := G) b v = finish c e := by
  obtain ⟨w,hw⟩ := π.surjective (lift b v)
  have used := (Det.preserves h w).mp (hw.symm ▸ hu)
  have outW := (h w).1 used
  rw [hw] at outW
  rcases outW with ⟨c,e,_,ha⟩ | ⟨c,e,ha,hf⟩
  · exact (lift_ne_arc b c v e ha).elim
  · rw [ha] at used
    exact ⟨c,e,mem_picked.mpr used,hf⟩

private theorem source_tail (h : Det.Good (Use S T H) Adj π) (hB : Boundary G)
    (b : Bool) {i : Fin l} (hi : i ∈ S) :
    ∃ e ∈ picked H b, e.val.1 = src i := by
  cases b
  · obtain ⟨c,e,he,hs⟩ := find_start h false (src i) hi
    cases c
    · exact ⟨e,he,lift_injective (G := G) false hs.symm⟩
    · exact ((hB e.val e.property).1 i (lift_injective (G := G) true hs.symm)).elim
  · obtain ⟨c,e,he,hf⟩ := find_finish h true (src i) hi
    cases c
    · exact ((hB e.val e.property).1 i (lift_injective (G := G) false hf.symm)).elim
    · exact ⟨e,he,lift_injective (G := G) true hf.symm⟩

private theorem sink_head (h : Det.Good (Use S T H) Adj π) (hB : Boundary G)
    (b : Bool) {j : Fin r} (hj : j ∈ T) :
    ∃ e ∈ picked H b, e.val.2 = snk j := by
  cases b
  · obtain ⟨c,e,he,hf⟩ := find_finish h false (snk j) hj
    cases c
    · exact ⟨e,he,lift_injective (G := G) false hf.symm⟩
    · exact ((hB e.val e.property).2 j (lift_injective (G := G) true hf.symm)).elim
  · obtain ⟨c,e,he,hs⟩ := find_start h true (snk j) hj
    cases c
    · exact ((hB e.val e.property).2 j (lift_injective (G := G) false hs.symm)).elim
    · exact ⟨e,he,lift_injective (G := G) true hs.symm⟩

private theorem lift_eq_mid {b c : Bool} {v : V l r u} {i : Fin u}
    (eq : lift (G := G) c v = lift b (mid i)) : c = b ∧ v = mid i := by
  rcases v with a | j | k
  · simp [lift,mid] at eq
  · simpa [lift,mid] using eq
  · simp [lift,mid] at eq

private theorem middle_incident (h : Det.Good (Use S T H) Adj π) (b : Bool) (i : Fin u)
    (hi : (b, Sum.inl i) ∈ H) :
    (∃ e ∈ picked H b, e.val.1 = mid i) ∧ (∃ e ∈ picked H b, e.val.2 = mid i) := by
  obtain ⟨c,e,he,hs⟩ := find_start h b (mid i) hi
  obtain ⟨d,f,hf,ht⟩ := find_finish h b (mid i) hi
  obtain ⟨hc,hstart⟩ := lift_eq_mid (G := G) (show
    lift c (if c then e.val.2 else e.val.1) = lift b (mid i) by cases c <;> exact hs.symm)
  obtain ⟨hd,hfinish⟩ := lift_eq_mid (G := G) (show
    lift d (if d then f.val.1 else f.val.2) = lift b (mid i) by cases d <;> exact ht.symm)
  subst c d
  cases b
  · exact ⟨⟨e,he,hstart⟩,⟨f,hf,hfinish⟩⟩
  · exact ⟨⟨f,hf,hfinish⟩,⟨e,he,hstart⟩⟩

private theorem filter_edges (b : Bool) (p : Edge l r u → Prop) [DecidablePred p] :
    ((edges H b).filter p).card =
      ((picked H b).filter (fun e => p e.val)).card := by
  have same : (edges H b).filter p =
      ((picked H b).filter (fun e => p e.val)).image Subtype.val := by
    ext a
    simp only [Finset.mem_filter, mem_edges, Finset.mem_image]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,ha⟩
      exact ⟨e,⟨he,ha⟩,rfl⟩
    · rintro ⟨e,⟨he,ha⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,ha⟩
  rw [same, Finset.card_image_of_injective _ Subtype.val_injective]

private theorem at_most_one {α : Type*} (E : Finset α) (p : α → Prop) [DecidablePred p]
    (h : (E.filter p).card ≤ 1) :
    (E.filter p).card = if ∃ e ∈ E, p e then 1 else 0 := by
  classical
  have yes : 0 < (E.filter p).card ↔ ∃ e ∈ E, p e := by
    simp [Finset.card_pos,Finset.Nonempty]
  by_cases hit : ∃ e ∈ E, p e
  · rw [ite_eq_left hit]
    have pos := yes.mpr hit
    omega
  · rw [ite_eq_right hit]
    have pos := yes.not.mpr hit
    omega

private theorem local_counts (h : Det.Good (Use S T H) Adj π) (b : Bool) (v : V l r u) :
    inc (edges H b) v ≤ 1 ∧ out (edges H b) v ≤ 1 ∧
      inc (edges H b) v = (if ∃ e ∈ picked H b, e.val.2 = v then 1 else 0) ∧
      out (edges H b) v = (if ∃ e ∈ picked H b, e.val.1 = v then 1 else 0) := by
  classical
  have hIn := filter_edges (H := H) b (fun e => e.2 = v)
  have hOut := filter_edges (H := H) b (fun e => e.1 = v)
  have incBound : ((picked H b).filter (fun e => e.val.2 = v)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a c ha hc
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc,ec⟩ := Finset.mem_filter.mp hc
    exact unique_endpoint h ha hc (Or.inr (ea.trans ec.symm))
  have outBound : ((picked H b).filter (fun e => e.val.1 = v)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a c ha hc
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc,ec⟩ := Finset.mem_filter.mp hc
    exact unique_endpoint h ha hc (Or.inl (ea.trans ec.symm))
  refine ⟨?_,?_,hIn.trans (at_most_one _ _ incBound),
    hOut.trans (at_most_one _ _ outBound)⟩
  · change ((edges H b).filter (fun e => e.2 = v)).card ≤ 1
    rwa [hIn]
  · change ((edges H b).filter (fun e => e.1 = v)).card ≤ 1
    rwa [hOut]

private theorem route (h : Det.Good (Use S T H) Adj π) (hB : Boundary G) (b : Bool) :
    Route (edges H b) S T := by
  classical
  intro v
  obtain ⟨hi,ho,hinc,hout⟩ := local_counts h b v
  refine ⟨hi,ho,?_⟩
  rw [hinc,hout]
  rcases v with i | i | j
  · have noHead : ¬ ∃ e ∈ picked H b, e.val.2 = src i := by
      rintro ⟨e,_,eq⟩
      exact (hB e.val e.property).1 i eq
    have tail : (∃ e ∈ picked H b, e.val.1 = src i) ↔ i ∈ S := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).1
        rw [eq] at used
        exact used
      · exact source_tail h hB b
    change ¬ ∃ e ∈ picked H b, e.val.2 = Sum.inl i at noHead
    change (∃ e ∈ picked H b, e.val.1 = Sum.inl i) ↔ i ∈ S at tail
    simp only [noHead, tail, ite_false]
    simp [src,snk]
  · have tail : (∃ e ∈ picked H b, e.val.1 = mid i) ↔ (b, Sum.inl i) ∈ H := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).1
        rw [eq] at used
        exact used
      · exact fun hi => (middle_incident h b i hi).1
    have head : (∃ e ∈ picked H b, e.val.2 = mid i) ↔ (b, Sum.inl i) ∈ H := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).2
        rw [eq] at used
        exact used
      · exact fun hi => (middle_incident h b i hi).2
    change (∃ e ∈ picked H b, e.val.1 = Sum.inr (Sum.inl i)) ↔ _ at tail
    change (∃ e ∈ picked H b, e.val.2 = Sum.inr (Sum.inl i)) ↔ _ at head
    simp only [tail, head]
    simp [src,snk]
  · have noTail : ¬ ∃ e ∈ picked H b, e.val.1 = snk j := by
      rintro ⟨e,_,eq⟩
      exact (hB e.val e.property).2 j eq
    have head : (∃ e ∈ picked H b, e.val.2 = snk j) ↔ j ∈ T := by
      constructor
      · rintro ⟨e,he,eq⟩
        have used := (endpoints h he).2
        rw [eq] at used
        exact used
      · exact sink_head h hB b
    change ¬ ∃ e ∈ picked H b, e.val.1 = Sum.inr (Sum.inr j) at noTail
    change (∃ e ∈ picked H b, e.val.2 = Sum.inr (Sum.inr j)) ↔ j ∈ T at head
    simp only [noTail, head, ite_false]
    simp [src,snk]

private def side (H : Finset (Hid G)) (b : Bool) : Finset (Hid G) :=
  H.filter (fun x => x.1 = b)

private theorem bit_bound (h : Det.Good (Use S T H) Adj π) (hB : Boundary G) (b : Bool) :
    2 * (edges H b).card ≤ (side H b).card + S.card := by
  classical
  let F := edges H b
  let arcs := (picked H b).image (fun e : ↥G => ((b,Sum.inr e) : Hid G))
  let mids := (Routes.internal F).image (fun i : Fin u => ((b,Sum.inl i) : Hid G))
  have mark (i : Fin u) (hi : i ∈ Routes.internal F) : (b,Sum.inl i) ∈ H := by
    obtain ⟨e,he,ht⟩ := (Routes.mem_internal i).mp hi
    obtain ⟨p,hp,rfl⟩ := mem_edges.mp he
    have used := (endpoints h hp).1
    rw [ht] at used
    exact used
  have arcSub : arcs ⊆ side H b := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨mem_picked.mp he,rfl⟩
  have midSub : mids ⊆ side H b := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨mark i hi,rfl⟩
  have disj : Disjoint arcs mids := by
    apply Finset.disjoint_left.mpr
    intro a ha hm
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hm
    cases congrArg Prod.snd eq
  have cardArcs : arcs.card = F.card := by
    have inj : Function.Injective (fun e : ↥G => ((b,Sum.inr e) : Hid G)) := by
      intro e f eq
      exact Sum.inr.inj (congrArg Prod.snd eq)
    dsimp [arcs,F,edges]
    rw [Finset.card_image_of_injective _ inj,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have cardMids : mids.card = (Routes.internal F).card := by
    apply Finset.card_image_of_injective
    intro i j eq
    exact Sum.inl.inj (congrArg Prod.snd eq)
  have both := Finset.card_le_card (Finset.union_subset arcSub midSub)
  rw [Finset.card_union_of_disjoint disj, cardArcs, cardMids] at both
  have cardF : F.card = S.card + (Routes.internal F).card :=
    Routes.card_route hB (subset_graph b) (route h hB b)
  change 2 * F.card ≤ _
  omega

theorem extract (hB : Boundary G) (h : Det.Good (Use S T H) Adj π) :
    ∃ F ⊆ G, Route F S T ∧ 4 * F.card ≤ H.card + 2 * S.card := by
  classical
  have h0 := bit_bound h hB false
  have h1 := bit_bound h hB true
  have split : (side H false).card + (side H true).card = H.card := by
    have cardSplit := Finset.card_filter_add_card_filter_not (s := H) (fun x => x.1 = false)
    have complement : H.filter (fun x => ¬ x.1 = false) = H.filter (fun x => x.1 = true) := by
      ext x
      simp only [Finset.mem_filter]
      cases x.1 <;> simp
    rw [complement] at cardSplit
    simpa only [side] using cardSplit
  by_cases smaller : (edges H false).card ≤ (edges H true).card
  · exact ⟨edges H false,subset_graph false,route h hB false,by omega⟩
  · exact ⟨edges H true,subset_graph true,route h hB true,by omega⟩

end PEqualNP.Outside.L_lib_2729.Extract
