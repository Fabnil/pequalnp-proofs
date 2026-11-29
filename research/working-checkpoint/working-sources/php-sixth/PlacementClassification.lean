import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace PnpResearch.Php54Placement

abbrev Big := Fin 5 × Fin 4

/-- A placement at q sets every other cell in its row or column to false. -/
abbrev kills (q v : Big) : Prop :=
  v ≠ q ∧ (v.1 = q.1 ∨ v.2 = q.2)

def frame (u v : Big) : Finset Big :=
  Finset.univ.filter fun q => kills q u ∧ kills q v

@[simp] theorem mem_frame {u v q : Big} : q ∈ frame u v ↔ kills q u ∧ kills q v := by
  simp [frame]

abbrev SameRow (u v : Big) : Prop := v.1 = u.1 ∧ v.2 ≠ u.2
abbrev SameColumn (u v : Big) : Prop := v.1 ≠ u.1 ∧ v.2 = u.2
abbrev OffAxis (u v : Big) : Prop := v.1 ≠ u.1 ∧ v.2 ≠ u.2

def MatchingTriple (u a b c : Big) : Prop :=
  OffAxis u a ∧ OffAxis u b ∧ OffAxis u c ∧
    (a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1) ∧
    (a.2 ≠ b.2 ∧ a.2 ≠ c.2 ∧ b.2 ≠ c.2)

def CornerTriple (u a b c : Big) : Prop :=
  ∃ (i : Fin 5) (j : Fin 4), i ≠ u.1 ∧ j ≠ u.2 ∧
    ({a, b, c} : Finset Big) = {(u.1, j), (i, u.2), (i, j)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frame_card_ge_two : ∀ u v : Big, 2 ≤ (frame u v).card := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem target_frame_card : ∀ u : Big, (frame u u).card = 7 := by
  decide +kernel

private theorem rowHit {u v : Big} {j : Fin 4} (hj : j ≠ u.2)
    (hv : v ≠ (u.1, j)) (ha : v.1 = u.1 ∨ v.2 = j) : (u.1, j) ∈ frame u v :=
  mem_frame.mpr ⟨⟨fun eq => hj (congrArg Prod.snd eq).symm, Or.inl rfl⟩, hv, ha⟩

private theorem colHit {u v : Big} {i : Fin 5} (hi : i ≠ u.1)
    (hv : v ≠ (i, u.2)) (ha : v.1 = i ∨ v.2 = u.2) : (i, u.2) ∈ frame u v :=
  mem_frame.mpr ⟨⟨fun eq => hi (congrArg Prod.fst eq).symm, Or.inr rfl⟩, hv, ha⟩

private theorem offRowHit {u v : Big} (h : OffAxis u v) : (u.1, v.2) ∈ frame u v :=
  rowHit h.2 (fun eq => h.1 (show v.1 = (u.1, v.2).1 from congrArg Prod.fst eq)) (Or.inr rfl)

private theorem offColHit {u v : Big} (h : OffAxis u v) : (v.1, u.2) ∈ frame u v :=
  colHit h.1 (fun eq => h.2 (show v.2 = (v.1, u.2).2 from congrArg Prod.snd eq)) (Or.inl rfl)

private theorem apart {u a b q : Big} (h : Disjoint (frame u a) (frame u b))
    (ha : q ∈ frame u a) (hb : q ∈ frame u b) : False :=
  Finset.disjoint_left.mp h ha hb

private theorem neTarget {u a b : Big} (h : Disjoint (frame u a) (frame u b)) : a ≠ u := by
  intro eq
  subst a
  have positive : 0 < (frame u b).card := lt_of_lt_of_le (by decide) (frame_card_ge_two u b)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp positive
  exact apart h (mem_frame.mpr ⟨(mem_frame.mp hq).1, (mem_frame.mp hq).1⟩) hq

private theorem position {u v : Big} (h : v ≠ u) :
    SameRow u v ∨ SameColumn u v ∨ OffAxis u v := by
  by_cases hr : v.1 = u.1 <;> by_cases hc : v.2 = u.2
  · exact (h (Prod.ext hr hc)).elim
  · exact Or.inl ⟨hr, hc⟩
  · exact Or.inr (Or.inl ⟨hr, hc⟩)
  · exact Or.inr (Or.inr ⟨hr, hc⟩)

private theorem outsideThree4 : ∀ a b c : Fin 4, ∃ j : Fin 4, j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  decide +kernel

private theorem outsideThree5 : ∀ a b c : Fin 5, ∃ i : Fin 5, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  decide +kernel

private theorem rowRow {u a b : Big} (ha : SameRow u a) (hb : SameRow u b)
    (h : Disjoint (frame u a) (frame u b)) : False := by
  obtain ⟨j, hu, haj, hbj⟩ := outsideThree4 u.2 a.2 b.2
  exact apart h
    (rowHit hu (fun eq => haj (congrArg Prod.snd eq).symm) (Or.inl ha.1))
    (rowHit hu (fun eq => hbj (congrArg Prod.snd eq).symm) (Or.inl hb.1))

private theorem colCol {u a b : Big} (ha : SameColumn u a) (hb : SameColumn u b)
    (h : Disjoint (frame u a) (frame u b)) : False := by
  obtain ⟨i, hu, hai, hbi⟩ := outsideThree5 u.1 a.1 b.1
  exact apart h
    (colHit hu (fun eq => hai (congrArg Prod.fst eq).symm) (Or.inr ha.2))
    (colHit hu (fun eq => hbi (congrArg Prod.fst eq).symm) (Or.inr hb.2))

private theorem rowOff {u a b : Big} (ha : SameRow u a) (hb : OffAxis u b)
    (h : Disjoint (frame u a) (frame u b)) : a.2 = b.2 := by
  by_contra ne
  exact apart h (rowHit hb.2 (fun eq => ne (show a.2 = (u.1, b.2).2 from congrArg Prod.snd eq)) (Or.inl ha.1))
    (offRowHit hb)

private theorem colOff {u a b : Big} (ha : SameColumn u a) (hb : OffAxis u b)
    (h : Disjoint (frame u a) (frame u b)) : a.1 = b.1 := by
  by_contra ne
  exact apart h (colHit hb.1 (fun eq => ne (show a.1 = (b.1, u.2).1 from congrArg Prod.fst eq)) (Or.inr ha.2))
    (offColHit hb)

private theorem offOff {u a b : Big} (ha : OffAxis u a) (hb : OffAxis u b)
    (h : Disjoint (frame u a) (frame u b)) : a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  refine ⟨?_, ?_⟩
  · intro eq
    exact apart h (offColHit ha) (by simpa only [eq] using offColHit hb)
  · intro eq
    exact apart h (offRowHit ha) (by simpa only [eq] using offRowHit hb)

private theorem cornerFrom {u a b c : Big} (ha : SameRow u a) (hb : SameColumn u b)
    (hc : OffAxis u c) (hac : Disjoint (frame u a) (frame u c))
    (hbc : Disjoint (frame u b) (frame u c)) : CornerTriple u a b c := by
  refine ⟨b.1, a.2, hb.1, ha.2, ?_⟩
  have ea : a = (u.1, a.2) := Prod.ext ha.1 rfl
  have eb : b = (b.1, u.2) := Prod.ext rfl hb.2
  have ec : c = (b.1, a.2) := Prod.ext (colOff hb hc hbc).symm (rowOff ha hc hac).symm
  exact congrArg₂ (fun (v : Big) (s : Finset Big) => insert v s) ea
    (congrArg₂ (fun (v w : Big) => ({v, w} : Finset Big)) eb ec)

private theorem cornerChange {u a b c d e f : Big}
    (same : ({a, b, c} : Finset Big) = {d, e, f}) (h : CornerTriple u d e f) :
    CornerTriple u a b c := by
  obtain ⟨i, j, hi, hj, he⟩ := h
  exact ⟨i, j, hi, hj, same.trans he⟩

private theorem classifyRow {u a b c : Big} (ha : SameRow u a)
    (hab : Disjoint (frame u a) (frame u b))
    (hac : Disjoint (frame u a) (frame u c))
    (hbc : Disjoint (frame u b) (frame u c)) : CornerTriple u a b c := by
  rcases position (neTarget hab.symm) with hb | hb | hb
  · exact (rowRow ha hb hab).elim
  · rcases position (neTarget hac.symm) with hc | hc | hc
    · exact (rowRow ha hc hac).elim
    · exact (colCol hb hc hbc).elim
    · exact cornerFrom ha hb hc hac hbc
  · rcases position (neTarget hac.symm) with hc | hc | hc
    · exact (rowRow ha hc hac).elim
    · apply cornerChange (d := a) (e := c) (f := b) ?_ (cornerFrom ha hc hb hab hbc.symm)
      ext v
      simp [or_comm]
    · exact ((offOff hb hc hbc).2 ((rowOff ha hb hab).symm.trans (rowOff ha hc hac))).elim

private theorem offWithoutRows {u a b c : Big}
    (ha : SameColumn u a ∨ OffAxis u a) (hb : SameColumn u b ∨ OffAxis u b)
    (hc : SameColumn u c ∨ OffAxis u c)
    (hab : Disjoint (frame u a) (frame u b))
    (hac : Disjoint (frame u a) (frame u c))
    (hbc : Disjoint (frame u b) (frame u c)) : OffAxis u a := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact (colCol ha hb hab).elim
    rcases hc with hc | hc
    · exact (colCol ha hc hac).elim
    exact ((offOff hb hc hbc).1 ((colOff ha hb hab).symm.trans (colOff ha hc hac))).elim
  · exact ha

/-- Disjoint frame hits force either three off-axis matching cells or three corner cells. -/
theorem classify {u a b c : Big}
    (hab : Disjoint (frame u a) (frame u b))
    (hac : Disjoint (frame u a) (frame u c))
    (hbc : Disjoint (frame u b) (frame u c)) :
    MatchingTriple u a b c ∨ CornerTriple u a b c := by
  by_cases ra : SameRow u a
  · exact Or.inr (classifyRow ra hab hac hbc)
  by_cases rb : SameRow u b
  · apply Or.inr
    apply cornerChange (d := b) (e := a) (f := c) ?_ (classifyRow rb hab.symm hbc hac)
    ext v
    simp [or_left_comm]
  by_cases rc : SameRow u c
  · apply Or.inr
    apply cornerChange (d := c) (e := a) (f := b) ?_ (classifyRow rc hac.symm hbc.symm hab)
    ext v
    simp [or_comm, or_left_comm]
  have pa := (position (neTarget hab)).resolve_left ra
  have pb := (position (neTarget hab.symm)).resolve_left rb
  have pc := (position (neTarget hac.symm)).resolve_left rc
  have oa := offWithoutRows pa pb pc hab hac hbc
  have ob := offWithoutRows pb pa pc hab.symm hbc hac
  have oc := offWithoutRows pc pa pb hac.symm hbc.symm hab
  have ab := offOff oa ob hab
  have ac := offOff oa oc hac
  have bc := offOff ob oc hbc
  exact Or.inl ⟨oa, ob, oc, ⟨ab.1, ac.1, bc.1⟩, ⟨ab.2, ac.2, bc.2⟩⟩

private theorem remainingColumn : ∀ u a b c v : Fin 4,
    a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c → b ≠ c →
    v ≠ u → v ≠ b → v ≠ c → v = a := by
  decide +kernel

/-- An extra negative cell in the first matching clause uses its column and the spare row. -/
theorem matching_extra_first {u a b c v : Big} (h : MatchingTriple u a b c)
    (hvb : Disjoint (frame u v) (frame u b)) (hvc : Disjoint (frame u v) (frame u c))
    (hne : v ≠ a) : OffAxis u v ∧ v.2 = a.2 ∧ v.1 ≠ a.1 ∧ v.1 ≠ b.1 ∧ v.1 ≠ c.1 := by
  obtain ⟨ha, hb, hc, ⟨_, _, rbc⟩, ⟨cab, cac, cbc⟩⟩ := h
  rcases position (neTarget hvb) with hr | hc' | ho
  · exact (cbc ((rowOff hr hb hvb).symm.trans (rowOff hr hc hvc))).elim
  · exact (rbc ((colOff hc' hb hvb).symm.trans (colOff hc' hc hvc))).elim
  · obtain ⟨rvb, cvb⟩ := offOff ho hb hvb
    obtain ⟨rvc, cvc⟩ := offOff ho hc hvc
    have col := remainingColumn u.2 a.2 b.2 c.2 v.2 ha.2 hb.2 hc.2 cab cac cbc ho.2 cvb cvc
    exact ⟨ho, col, fun eq => hne (Prod.ext eq col), rvb, rvc⟩

/-- In the corner case the other two clauses leave room for only the first cell. -/
theorem corner_extra_first {u a b c v : Big} (h : CornerTriple u a b c)
    (hvb : Disjoint (frame u v) (frame u b)) (hvc : Disjoint (frame u v) (frame u c)) :
    v = a := by
  obtain ⟨i, j, hi, hj, eq⟩ := h
  let r : Big := (u.1, j)
  let s : Big := (i, u.2)
  let t : Big := (i, j)
  change ({a, b, c} : Finset Big) = {r, s, t} at eq
  have rShape : SameRow u r := ⟨rfl, hj⟩
  have sShape : SameColumn u s := ⟨hi, rfl⟩
  have tShape : OffAxis u t := ⟨hi, hj⟩
  have rs : r ≠ s := by simp [r, s, hj]
  have rt : r ≠ t := by simp [r, t, Ne.symm hi]
  have st : s ≠ t := by simp [s, t, Ne.symm hj]
  have other (w : Big) (mem : w ∈ ({r, s, t} : Finset Big)) (hne : w ≠ a) :
      Disjoint (frame u v) (frame u w) := by
    rw [← eq] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with ew | ew | ew
    · exact (hne ew).elim
    · rw [ew]; exact hvb
    · rw [ew]; exact hvc
  have mem : a ∈ ({r, s, t} : Finset Big) := by rw [← eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with ea | ea | ea
  · have vs := other s (by simp) (ea.symm ▸ rs.symm)
    have vt := other t (by simp) (ea.symm ▸ rt.symm)
    rcases position (neTarget hvb) with hR | hS | hT
    · have col := rowOff hR tShape vt
      exact (Prod.ext hR.1 col : v = r).trans ea.symm
    · exact (colCol hS sShape vs).elim
    · exact ((offOff hT tShape vt).1 (colOff sShape hT vs.symm).symm).elim
  · have vr := other r (by simp) (ea.symm ▸ rs)
    have vt := other t (by simp) (ea.symm ▸ st.symm)
    rcases position (neTarget hvb) with hR | hS | hT
    · exact (rowRow hR rShape vr).elim
    · have row := colOff hS tShape vt
      exact (Prod.ext row hS.2 : v = s).trans ea.symm
    · exact ((offOff hT tShape vt).2 (rowOff rShape hT vr.symm).symm).elim
  · have vr := other r (by simp) (ea.symm ▸ rt)
    have vs := other s (by simp) (ea.symm ▸ st)
    rcases position (neTarget hvb) with hR | hS | hT
    · exact (rowRow hR rShape vr).elim
    · exact (colCol hS sShape vs).elim
    · exact (Prod.ext (colOff sShape hT vs.symm).symm (rowOff rShape hT vr.symm).symm :
        v = t).trans ea.symm

private theorem remainingRow : ∀ u a b c v w : Fin 5,
    a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c → b ≠ c →
    v ≠ u → v ≠ a → v ≠ b → v ≠ c →
    w ≠ u → w ≠ a → w ≠ b → w ≠ c → v = w := by
  intro u a b c v w hau hbu hcu hab hac hbc hvu hva hvb hvc hwu hwa hwb hwc
  by_contra hvw
  let rows : Finset (Fin 5) := {w, v, a, b, c, u}
  have hcard : rows.card = 6 := by
    simp [rows, Finset.card_insert_of_notMem, hau, hbu, hcu, hab, hac, hbc,
      hvu, hva, hvb, hvc, hwu, hwa, hwb, hwc, Ne.symm hvw]
  have hmax := Finset.card_le_card (Finset.subset_univ rows)
  rw [hcard] at hmax
  exact (show ¬ (6 : ℕ) ≤ (Finset.univ : Finset (Fin 5)).card by decide) hmax

/-- Two distinct matching clauses cannot both have an extra negative cell. -/
theorem matching_no_two_extras {u a b c v w : Big} (h : MatchingTriple u a b c)
    (hv : v ≠ a) (hw : w ≠ b)
    (hvb : Disjoint (frame u v) (frame u b)) (hvc : Disjoint (frame u v) (frame u c))
    (hwa : Disjoint (frame u w) (frame u a)) (hwc : Disjoint (frame u w) (frame u c))
    (hvw : Disjoint (frame u v) (frame u w)) : False := by
  obtain ⟨ha, hb, hc, ⟨rab, rac, rbc⟩, ⟨cab, cac, cbc⟩⟩ := h
  have swap : MatchingTriple u b a c :=
    ⟨hb, ha, hc, ⟨rab.symm, rbc, rac⟩, ⟨cab.symm, cbc, cac⟩⟩
  have original : MatchingTriple u a b c :=
    ⟨ha, hb, hc, ⟨rab, rac, rbc⟩, ⟨cab, cac, cbc⟩⟩
  obtain ⟨ov, _, hva, hvb', hvc'⟩ := matching_extra_first original hvb hvc hv
  obtain ⟨ow, _, hwb, hwa', hwc'⟩ := matching_extra_first swap hwa hwc hw
  have eq := remainingRow u.1 a.1 b.1 c.1 v.1 w.1 ha.1 hb.1 hc.1 rab rac rbc
    ov.1 hva hvb' hvc' ow.1 hwa' hwb hwc'
  exact (offOff ov ow hvw).1 eq

end PnpResearch.Php54Placement
