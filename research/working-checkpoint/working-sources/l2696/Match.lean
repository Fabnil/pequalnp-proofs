namespace PEqualNP.Outside.L_lib_2696.Match

open Base Finset

variable {α : Type} [Fintype α] {d : ℕ}

def endAt (l r : α → Fin d) (bits : α → Bool) (a : α) : Fin d :=
  if bits a = true then l a else r a

def choices (l r : α → Fin d) (bits : α → Bool) : Finset (Fin d) :=
  univ.image (endAt l r bits)

omit [Fintype α] in
theorem endAt_injective {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    Function.Injective (endAt l r bits) := by
  intro a b h
  by_cases ha : bits a = true <;> by_cases hb : bits b = true
  · exact hl (by simpa [endAt, ha, hb] using h)
  · exact False.elim (sep a b (by simpa [endAt, ha, hb] using h))
  · exact False.elim (sep b a (by simpa [endAt, ha, hb] using h.symm))
  · exact hr (by simpa [endAt, ha, hb] using h)

theorem card_choices {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    (choices l r bits).card = Fintype.card α := by
  rw [choices, card_image_of_injective _ (endAt_injective hl hr sep bits), card_univ]

theorem left_mem {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    l a ∈ choices l r bits ↔ bits a = true := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · have eq : b = a := hl (by simpa [endAt, h] using hb)
      simpa [eq] using h
    · exact False.elim (sep a b (by simpa [endAt, h] using hb.symm))
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

theorem right_mem {l r : α → Fin d} (hr : Function.Injective r)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    r a ∈ choices l r bits ↔ bits a = false := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · exact False.elim (sep b a (by simpa [endAt, h] using hb))
    · have eq : b = a := hr (by simpa [endAt, h] using hb)
      simpa [eq] using h
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

def read (l : α → Fin d) (C : Finset (Fin d)) (a : α) : Bool :=
  decide (l a ∈ C)

theorem read_choices {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    read l (choices l r bits) = bits := by
  funext a
  cases h : bits a <;> simp [read, left_mem hl sep, h]

theorem choices_subset {l r : α → Fin d} {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {C : Finset (Fin d)} (hC : cover E C) :
    choices l r (read l C) ⊆ C := by
  intro v hv
  obtain ⟨a, _, ha⟩ := mem_image.mp hv
  subst v
  by_cases h : l a ∈ C
  · simp [endAt, read, h]
  · have h' := (hC (l a, r a) (hedge a)).resolve_left h
    simpa [endAt, read, h] using h'

theorem choices_eq_of_small {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b)
    {E : Finset (Fin d × Fin d)} (hedge : ∀ a, (l a, r a) ∈ E)
    {C : Finset (Fin d)} (hC : cover E C) (hsmall : C.card ≤ Fintype.card α) :
    choices l r (read l C) = C :=
  eq_of_subset_of_card_le (choices_subset hedge hC) (by
    rw [card_choices hl hr sep]
    exact hsmall)

theorem minimum_iff_choices (l r : α → Fin d) (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {B : Finset (Fin d)} (hB : cover E B)
    (hBcard : B.card ≤ Fintype.card α) {C : Finset (Fin d)} :
    minimum E C ↔ cover E C ∧ ∃ bits, choices l r bits = C := by
  constructor
  · intro h
    exact ⟨h.1, read l C, choices_eq_of_small hl hr sep hedge h.1 ((h.2 _ hB).trans hBcard)⟩
  · rintro ⟨hC, bits, rfl⟩
    refine ⟨hC, fun V hV => ?_⟩
    rw [card_choices hl hr sep, ← card_choices hl hr sep (read l V)]
    exact card_le_card (choices_subset hedge hV)

end PEqualNP.Outside.L_lib_2696.Match
