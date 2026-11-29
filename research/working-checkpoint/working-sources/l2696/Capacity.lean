namespace PEqualNP.Outside.L_lib_2696.Capacity

open Base
open Classical
open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] {t d D : Nat}

omit [Fintype α] in
private theorem card_rows (A : Finset (α × α)) (index : α → Fin t) :
    A.card = ∑ i, (A.filter (fun z => index z.1 = i)).card :=
  Finset.card_eq_sum_card_fiberwise (f := fun (z : α × α) => index z.1)
    (fun _ _ => Finset.mem_univ _)

private theorem row_lower {A : Finset (α × α)} {H : Finset (Fin t × Fin t)}
    {index : α → Fin t} {b : Fin t → Nat}
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hp : ∀ i, 0 < b i) (hm : ∀ a : α, (a,a) ∈ A)
    (hn : ∀ z ∈ H, z.1 ≠ z.2)
    (hx : ∀ z ∈ H, ∃ p ∈ A, index p.1 = z.1 ∧ index p.2 = z.2)
    (ho : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (a,c) ∈ A)
    (i : Fin t) :
    inside (b i) + (H.filter (fun z => z.1 = i)).card ≤
      (A.filter (fun z => index z.1 = i)).card := by
  let fiber : Finset α := Finset.univ.filter (fun a => index a = i)
  let row : Finset (α × α) := A.filter (fun z => index z.1 = i)
  let within := row.filter (fun z => index z.2 = i)
  let across := row.filter (fun z => index z.2 ≠ i)
  let matched := within.filter (fun z => z.1 = z.2)
  let extra := within.filter (fun z => z.1 ≠ z.2)
  have splitRow : within.card + across.card = row.card :=
    Finset.card_filter_add_card_filter_not (s := row) (fun z => index z.2 = i)
  have splitWithin : matched.card + extra.card = within.card :=
    Finset.card_filter_add_card_filter_not (s := within) (fun z => z.1 = z.2)
  have matchedImage : fiber ⊆ matched.image Prod.fst := by
    intro a ha
    have hi : index a = i := (Finset.mem_filter.mp ha).2
    apply Finset.mem_image.mpr
    exact ⟨(a,a), by simp [matched, within, row, hm a, hi], rfl⟩
  have matchedCount : b i ≤ matched.card := by
    rw [hb i]
    exact (Finset.card_le_card matchedImage).trans Finset.card_image_le
  have diagonalCount : inside (b i) ≤ within.card := by
    by_cases hi : b i = 1
    · simp only [inside, hi, ite_true, Nat.add_zero]
      omega
    · have hlarge : 1 < b i := by have := hp i; omega
      have extraImage : fiber ⊆ extra.image Prod.fst := by
        intro a ha
        have hai : index a = i := (Finset.mem_filter.mp ha).2
        obtain ⟨c, hc, hne, hac⟩ := ho a (by simpa only [hai] using hlarge)
        apply Finset.mem_image.mpr
        exact ⟨(a,c), by simp [extra, within, row, hac, hai, hc, hne.symm], rfl⟩
      have extraCount : b i ≤ extra.card := by
        rw [hb i]
        exact (Finset.card_le_card extraImage).trans Finset.card_image_le
      simp only [inside, ite_eq_right hi]
      omega
  have acrossImage : H.filter (fun z => z.1 = i) ⊆
      across.image (fun p => (index p.1, index p.2)) := by
    intro z hz
    obtain ⟨hzH, hzi⟩ := Finset.mem_filter.mp hz
    obtain ⟨p, hp, hp₁, hp₂⟩ := hx z hzH
    have hpi : index p.1 = i := hp₁.trans hzi
    have hpj : index p.2 ≠ i := by
      rw [hp₂, ← hzi]
      exact (hn z hzH).symm
    exact Finset.mem_image.mpr ⟨p, by simp [across, row, hp, hpi, hpj], Prod.ext hp₁ hp₂⟩
  have acrossCount : (H.filter (fun z => z.1 = i)).card ≤ across.card :=
    (Finset.card_le_card acrossImage).trans Finset.card_image_le
  change _ ≤ row.card
  omega

private theorem row_upper {A : Finset (α × α)} {index : α → Fin t} {b : Fin t → Nat}
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hd : ∀ a, (A.filter (fun z => z.1 = a)).card ≤ D) (i : Fin t) :
    (A.filter (fun z => index z.1 = i)).card ≤ D * b i := by
  let row : Finset (α × α) := A.filter (fun z => index z.1 = i)
  let fiber : Finset α := Finset.univ.filter (fun a => index a = i)
  have hf : fiber.card = b i := (hb i).symm
  have maps : (row : Set (α × α)).MapsTo Prod.fst fiber := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  calc
    row.card = ∑ a ∈ fiber, (row.filter (fun z => z.1 = a)).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _a ∈ fiber, D := by
      apply Finset.sum_le_sum
      intro a _
      apply le_trans (Finset.card_le_card _) (hd a)
      intro z hz
      obtain ⟨hz, hza⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hza⟩
    _ = D * b i := by simp [hf, Nat.mul_comm]

private theorem mem_flip {β : Type*} [DecidableEq β] {F : Finset (β × β)} {z : β × β} :
    z ∈ F.image Prod.swap ↔ z.swap ∈ F := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simpa using hp
  · intro hz
    exact Finset.mem_image.mpr ⟨z.swap, hz, by simp⟩

private theorem card_filter_flip {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (F : Finset (β × β)) (f : β → γ) (a : γ) :
    ((F.image Prod.swap).filter (fun z => f z.1 = a)).card =
      (F.filter (fun z => f z.2 = a)).card := by
  have eq : (F.image Prod.swap).filter (fun z => f z.1 = a) =
      (F.filter (fun z => f z.2 = a)).image Prod.swap := by
    ext z
    simp only [Finset.mem_filter, mem_flip, Prod.snd_swap]
  rw [eq, Finset.card_image_of_injective _ Prod.swap_injective]

omit [Fintype α] in
private theorem slot_degree {A : Finset (α × α)} {E : Finset (Fin d × Fin d)}
    (slot : α × α → Fin d × Fin d) (inj : Function.Injective slot)
    (contained : ∀ z ∈ A, slot z ∈ E)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (coord : α × α → α) (point : α → Fin d)
    (coord_eq : ∀ z, (slot z).1 = point (coord z) ∨ (slot z).2 = point (coord z))
    (a : α) : (A.filter (fun z => coord z = a)).card ≤ D := by
  let row := A.filter (fun z => coord z = a)
  have sub : row.image slot ⊆ E.filter (fun z => z.1 = point a ∨ z.2 = point a) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpA, hpa⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨contained p hpA, hpa ▸ coord_eq p⟩
  calc
    row.card = (row.image slot).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ _ := (Finset.card_le_card sub).trans (deg (point a))

theorem capacity {E : Finset (Fin d × Fin d)} {left : Finset (Fin d)}
    {l r : α → Fin d} {index : α → Fin t} {R : Fin t → Fin t → Prop} {b : Fin t → Nat}
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hm : ∀ a, (l a, r a) ∈ E)
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hp : ∀ i, 0 < b i)
    (cross : ∀ i j, (i,j) ∈ boundary R →
      ∃ a c, index a = i ∧ index c = j ∧ (l a, r c) ∈ E)
    (out : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (l a,r c) ∈ E)
    (inc : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (l c,r a) ∈ E) :
    2 * (∑ i, b i) ≤ d ∧
      (∑ i, inside (b i)) + (boundary R).card ≤ E.card ∧
      ∀ i, inside (b i) + ((boundary R).filter (fun z => z.1 = i)).card ≤ D * b i ∧
        inside (b i) + ((boundary R).filter (fun z => z.2 = i)).card ≤ D * b i := by
  let H := boundary R
  let slot : α × α → Fin d × Fin d := fun z => (l z.1, r z.2)
  let A : Finset (α × α) := Finset.univ.filter (fun z => slot z ∈ E)
  have slotInj : Function.Injective slot := by
    intro a c h
    exact Prod.ext (hl (congrArg Prod.fst h)) (hr (congrArg Prod.snd h))
  have a_mem (z : α × α) : z ∈ A ↔ slot z ∈ E := by simp [A]
  have a_subset : A.image slot ⊆ E := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact (a_mem a).mp ha
  have aCard : A.card ≤ E.card :=
    (Finset.card_image_of_injective _ slotInj).symm ▸ Finset.card_le_card a_subset
  have matchA (a : α) : (a,a) ∈ A := (a_mem (a,a)).mpr (hm a)
  have noLoop (z : Fin t × Fin t) (hz : z ∈ H) : z.1 ≠ z.2 :=
    (mem_boundary.mp hz).1
  have crossA (z : Fin t × Fin t) (hz : z ∈ H) :
      ∃ p ∈ A, index p.1 = z.1 ∧ index p.2 = z.2 := by
    obtain ⟨a,c,ha,hc,hac⟩ := cross z.1 z.2 hz
    exact ⟨(a,c), (a_mem _).mpr hac, ha, hc⟩
  have outA (a : α) (h : 1 < b (index a)) :
      ∃ c, index c = index a ∧ c ≠ a ∧ (a,c) ∈ A := by
    obtain ⟨c,hc,hn,he⟩ := out a h
    exact ⟨c,hc,hn,(a_mem _).mpr he⟩
  have inA (a : α) (h : 1 < b (index a)) :
      ∃ c, index c = index a ∧ c ≠ a ∧ (c,a) ∈ A := by
    obtain ⟨c,hc,hn,he⟩ := inc a h
    exact ⟨c,hc,hn,(a_mem _).mpr he⟩
  have rowsLow := row_lower hb hp matchA noLoop crossA outA
  have rowsHigh := row_upper hb
    (slot_degree slot slotInj (fun z => (a_mem z).mp) deg Prod.fst l (fun _ => Or.inl rfl))
  have colsDegree := slot_degree slot slotInj (fun z => (a_mem z).mp)
    deg Prod.snd r (fun _ => Or.inr rfl)
  have colsLow (i : Fin t) :
      inside (b i) + (H.filter (fun z => z.2 = i)).card ≤
        (A.filter (fun z => index z.2 = i)).card := by
    have hflip (z : Fin t × Fin t) (hz : z ∈ H.image Prod.swap) :
        ∃ p ∈ A.image Prod.swap, index p.1 = z.1 ∧ index p.2 = z.2 := by
      obtain ⟨p,hpA,hp₁,hp₂⟩ := crossA z.swap (mem_flip.mp hz)
      exact ⟨p.swap, mem_flip.mpr (by simpa using hpA), hp₂, hp₁⟩
    have h := row_lower hb hp
      (fun a => mem_flip.mpr (matchA a))
      (fun z hz => (noLoop z.swap (mem_flip.mp hz)).symm) hflip
      (fun a ha => by
        obtain ⟨c,hc,hn,hca⟩ := inA a ha
        exact ⟨c,hc,hn, mem_flip.mpr hca⟩) i
    have hh : ((H.image Prod.swap).filter (fun z => z.1 = i)).card =
        (H.filter (fun z => z.2 = i)).card := card_filter_flip H id i
    rw [hh, card_filter_flip A index i] at h
    exact h
  have colsHigh (i : Fin t) :
      (A.filter (fun z => index z.2 = i)).card ≤ D * b i := by
    have h := row_upper (A := A.image Prod.swap) hb
      (fun a => (card_filter_flip A id a).trans_le (colsDegree a)) i
    simpa only [card_filter_flip A index i] using h
  refine ⟨?_, ?_, fun i => ⟨(rowsLow i).trans (rowsHigh i), (colsLow i).trans (colsHigh i)⟩⟩
  · have total : Fintype.card α = ∑ i, b i := by
      simpa only [Finset.card_univ, hb] using
        (Finset.card_eq_sum_card_fiberwise (f := index) (s := (Finset.univ : Finset α))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have combined : Function.Injective (Sum.elim l r) := by
      intro a c h
      rcases a with a | a <;> rcases c with c | c
      · exact congrArg Sum.inl (hl h)
      · have he : l a = r c := h
        have hx : l a ∈ left := (shore _ (hm a)).1
        have hy : r c ∈ left := he ▸ hx
        exact ((shore _ (hm c)).2 hy).elim
      · have he : l c = r a := h.symm
        have hx : l c ∈ left := (shore _ (hm c)).1
        have hy : r a ∈ left := he ▸ hx
        exact ((shore _ (hm a)).2 hy).elim
      · exact congrArg Sum.inr (hr h)
    have card := Fintype.card_le_of_injective _ combined
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.two_mul, total] using card
  · have hH : H.card = ∑ i, (H.filter (fun z => z.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun _ _ => Finset.mem_univ _)
    change (∑ i, inside (b i)) + H.card ≤ E.card
    rw [hH, ← Finset.sum_add_distrib]
    apply le_trans _ aCard
    rw [card_rows A index]
    exact Finset.sum_le_sum (fun i _ => rowsLow i)

end

end PEqualNP.Outside.L_lib_2696.Capacity
