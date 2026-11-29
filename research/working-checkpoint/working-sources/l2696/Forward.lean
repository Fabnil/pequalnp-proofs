namespace PEqualNP.Outside.L_lib_2696.Forward

open Base Finset

theorem matching_host {n D k e d : ℕ} {m : Finset (Fin n) → ℕ}
    (hm : ∀ X, 0 < m X) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (p : Fin n → Fin d) (hd : d ≤ k) (he : E.card ≤ e)
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (counts : ∀ X, coverCount E p X = m X)
    {α : Type} [Fintype α] (l r : α → Fin d)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (matched : ∀ a, (l a,r a) ∈ E)
    (B : Finset (Fin d)) (hB : cover E B) (hBcard : B.card ≤ Fintype.card α) :
    PosetData n D k e m := by
  classical
  have lmem (a : α) : l a ∈ left := (shore _ (matched a)).1
  have rout (a : α) : r a ∉ left := (shore _ (matched a)).2
  have sep (a b : α) : l a ≠ r b := fun eq => rout b (eq ▸ lmem a)
  let base := Match.read l B
  have hbase : ForwardBits.legal E l r base := by
    change cover E (Match.choices l r (Match.read l B))
    rw [Match.choices_eq_of_small hl hr sep matched hB hBcard]
    exact hB
  have witness (X : Finset (Fin n)) :
      ∃ f, ForwardBits.legal E l r f ∧ coverPattern p (Match.choices l r f) = X := by
    have h : 0 < coverCount E p X := by rw [counts X]; exact hm X
    unfold coverCount at h
    obtain ⟨C,hC⟩ := card_pos.mp h
    have hc := (mem_filter.mp hC).2
    obtain ⟨legal,f,eq⟩ :=
      (Match.minimum_iff_choices l r hl hr sep matched hB hBcard (C := C)).mp ⟨hc.1,hc.2.2⟩
    exact ⟨f,by simpa only [ForwardBits.legal,eq] using legal,
      by simpa only [eq] using hc.2.1⟩
  let A := ForwardBits.Active E l r
  let activeFintype : Fintype A := Fintype.ofFinite A
  let q : Quot.Model (ForwardBits.edge E l r) := Quot.model (α := A) (ForwardBits.edge E l r)
  have hports : ∀ i, ∃ a : A, p i = l a.val ∨ p i = r a.val := by
    intro i
    obtain ⟨f,hf,hf0⟩ := witness ∅
    obtain ⟨g,hg,hg1⟩ := witness {i}
    have pf : p i ∈ Match.choices l r f := by
      by_contra absent
      have h := mem_coverPattern.mpr absent
      rw [hf0] at h
      exact notMem_empty i h
    have pg : p i ∉ Match.choices l r g := by
      apply mem_coverPattern.mp
      rw [hg1]
      exact mem_singleton_self i
    exact ForwardBits.port_active hf hg pf pg
  choose portPair hport using hports
  let ip (i : Fin n) : Fin q.t := q.index (portPair i)
  let flip : Finset (Fin n) := univ.filter (fun i => p i = l (portPair i).val)
  have pattern (f : α → Bool) (I : Finset (Fin q.t))
      (agree : ∀ a : A, q.index a ∈ I ↔ f a.val = true) :
      idealPattern ip flip I = coverPattern p (Match.choices l r f) := by
    ext i
    rw [mem_idealPattern,mem_coverPattern]
    change ((q.index (portPair i) ∈ I ↔ i ∉ flip) ↔ p i ∉ Match.choices l r f)
    rw [agree]
    rcases hport i with hp | hp
    · have hflip : i ∈ flip := mem_filter.mpr ⟨mem_univ _,hp⟩
      rw [hp,Match.left_mem hl sep]
      simp [hflip]
    · have hflip : i ∉ flip := by
        intro h
        exact sep _ _ (((mem_filter.mp h).2).symm.trans hp)
      rw [hp,Match.right_mem hr sep]
      cases f (portPair i).val <;> simp [hflip]
  have closed {f : α → Bool} (hf : ForwardBits.legal E l r f) :
      ∀ a b : A, ForwardBits.edge E l r a b → f b.val = true → f a.val = true :=
    ForwardBits.restrict_closed hl hr sep hf
  have incomparable : ∀ i j, q.R (ip i) (ip j) → i = j := by
    intro i j hij
    let X : Finset (Fin n) := univ.filter (fun a => (a = j ↔ a ∉ flip))
    obtain ⟨f,hf,hX⟩ := witness X
    let I := Quot.asIdeal q (fun a : A => f a.val)
    have hi : ideal q.R I := Quot.asIdeal_isIdeal q (closed hf)
    have heq : idealPattern ip flip I = X :=
      (pattern f I (Quot.mem_asIdeal q (closed hf))).trans hX
    have criterion (a : Fin n) : ip a ∈ I ↔ a = j := by
      have hh : (ip a ∈ I ↔ a ∉ flip) ↔ (a = j ↔ a ∉ flip) := by
        rw [← mem_idealPattern, heq]
        simp [X]
      by_cases hb : a ∉ flip
      · simpa [hb] using hh
      · have neg : (¬ ip a ∈ I) ↔ (¬ a = j) := by simpa [hb] using hh
        simpa only [not_not] using not_congr neg
    exact (criterion i).mp (hi _ _ hij ((criterion j).mpr rfl))
  have inj : Function.Injective ip := fun i j h => incomparable i j (h ▸ q.refl (ip i))
  have cross (i j : Fin q.t) (h : (i,j) ∈ boundary q.R) :
      ∃ a c : A, q.index a = i ∧ q.index c = j ∧ (l a.val,r c.val) ∈ E := by
    obtain ⟨ne,rel,mid⟩ := mem_boundary.mp h
    exact q.cross i j ne rel mid
  have out (a : A) (h : 1 < q.b (q.index a)) :
      ∃ c : A, q.index c = q.index a ∧ c ≠ a ∧ (l a.val,r c.val) ∈ E := by
    obtain ⟨c,hac,hi,hac'⟩ := q.insideOut a h
    exact ⟨c,hi,Ne.symm hac,hac'⟩
  have inc (a : A) (h : 1 < q.b (q.index a)) :
      ∃ c : A, q.index c = q.index a ∧ c ≠ a ∧ (l c.val,r a.val) ∈ E := by
    obtain ⟨c,hac,hi,hac'⟩ := q.insideIn a h
    exact ⟨c,hi,Ne.symm hac,hac'⟩
  have lInj : Function.Injective (fun a : A => l a.val) := fun _ _ h => Subtype.ext (hl h)
  have rInj : Function.Injective (fun a : A => r a.val) := fun _ _ h => Subtype.ext (hr h)
  obtain ⟨boundV,boundE,boundD⟩ :=
    Capacity.capacity lInj rInj (fun a => matched a.val) shore deg q.b_eq q.b_pos cross out inc
  refine ⟨q.t,q.R,ip,flip,q.b,q.refl,q.trans,q.antisymm,inj,incomparable,q.b_pos,
    boundV.trans hd,boundE.trans he,boundD,?_⟩
  let F (C : Finset (Fin d)) : Finset (Fin q.t) :=
    Quot.asIdeal q (fun a : A => Match.read l C a.val)
  let G (I : Finset (Fin q.t)) : Finset (Fin d) :=
    Match.choices l r (ForwardBits.extend E l r base (Quot.asBits q I))
  have readCover (C : Finset (Fin d)) (hC : minimum E C) :
      Match.choices l r (Match.read l C) = C :=
    Match.choices_eq_of_small hl hr sep matched hC.1 ((hC.2 _ hB).trans hBcard)
  have readLegal (C : Finset (Fin d)) (hC : minimum E C) :
      ForwardBits.legal E l r (Match.read l C) := by
    change cover E (Match.choices l r (Match.read l C))
    rw [readCover C hC]
    exact hC.1
  have gMin (I : Finset (Fin q.t)) (hI : ideal q.R I) : minimum E (G I) := by
    let f := ForwardBits.extend E l r base (Quot.asBits q I)
    have hf : ForwardBits.legal E l r f :=
      ForwardBits.extend_legal shore lmem rout hl hr sep hbase (Quot.closed_asBits q hI)
    exact (Match.minimum_iff_choices l r hl hr sep matched hB hBcard).mpr ⟨hf,f,rfl⟩
  have gPattern (I : Finset (Fin q.t)) : idealPattern ip flip I = coverPattern p (G I) := by
    apply pattern
    intro a
    rw [ForwardBits.extend_active,Quot.asBits_eq_true]
  have fPattern (C : Finset (Fin d)) (hC : minimum E C) :
      idealPattern ip flip (F C) = coverPattern p C := by
    have h := pattern (Match.read l C) (F C) (Quot.mem_asIdeal q (closed (readLegal C hC)))
    rwa [readCover C hC] at h
  intro X
  rw [← counts X]
  unfold idealCount coverCount
  refine Finset.card_nbij' G F ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨_,hi,hx⟩ := Finset.mem_filter.mp hI
    have min := gMin I hi
    exact Finset.mem_filter.mpr ⟨mem_univ _,min.1,(gPattern I).symm.trans hx,min.2⟩
  · intro C hC
    obtain ⟨_,hc,hx,hmC⟩ := Finset.mem_filter.mp hC
    let min : minimum E C := ⟨hc,hmC⟩
    exact Finset.mem_filter.mpr
      ⟨mem_univ _,Quot.asIdeal_isIdeal q (closed (readLegal C min)),(fPattern C min).trans hx⟩
  · intro I hI
    have actual : (fun a : A => Match.read l (G I) a.val) = Quot.asBits q I := by
      dsimp only [G]
      rw [Match.read_choices hl sep]
      funext a
      exact ForwardBits.extend_active base (Quot.asBits q I) a
    change Quot.asIdeal q (fun a : A => Match.read l (G I) a.val) = I
    rw [actual,Quot.asIdeal_asBits]
  · intro C hC
    obtain ⟨_,hc,_,hmC⟩ := Finset.mem_filter.mp hC
    let min : minimum E C := ⟨hc,hmC⟩
    dsimp only [G,F]
    rw [Quot.asBits_asIdeal q (closed (readLegal C min)),
      ForwardBits.extend_restrict hbase (readLegal C min),readCover C min]

theorem forward {n D k e : ℕ} {m : Finset (Fin n) → ℕ} (hm : ∀ X, 0 < m X) :
    Host n D k e m → PosetData n D k e m := by
  classical
  rintro ⟨d,E,left,p,hd,he,shore,deg,_,counts⟩
  obtain ⟨M,P,Q,hsub,hleft,hright,hcov,hcard⟩ := Cover.konig E
  let l (a : ↥M) := a.val.1
  let r (a : ↥M) := a.val.2
  have hl : Function.Injective l := fun a b eq => Subtype.ext (hleft _ a.property _ b.property eq)
  have hr : Function.Injective r := fun a b eq => Subtype.ext (hright _ a.property _ b.property eq)
  have matched (a : ↥M) : (l a,r a) ∈ E := hsub a.property
  have hB : cover E (P ∪ Q) := fun z hz => (hcov z hz).imp
    (Finset.mem_union_left _) (Finset.mem_union_right _)
  have hBcard : (P ∪ Q).card ≤ Fintype.card ↥M := by
    rw [Fintype.card_coe]
    exact (Finset.card_union_le P Q).trans hcard
  exact matching_host hm E left p hd he shore deg counts l r hl hr matched (P ∪ Q) hB hBcard

end PEqualNP.Outside.L_lib_2696.Forward
