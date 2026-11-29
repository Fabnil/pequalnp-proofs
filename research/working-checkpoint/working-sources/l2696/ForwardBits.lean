namespace PEqualNP.Outside.L_lib_2696.ForwardBits

open Base

variable {α : Type} [Fintype α] {d : Nat}

def legal (E : Finset (Fin d × Fin d)) (l r : α → Fin d) (bits : α → Bool) : Prop :=
  cover E (Match.choices l r bits)

def varies (E : Finset (Fin d × Fin d)) (l r : α → Fin d) (a : α) : Prop :=
  (∃ bits, legal E l r bits ∧ bits a = true) ∧
    (∃ bits, legal E l r bits ∧ bits a = false)

abbrev Active (E : Finset (Fin d × Fin d)) (l r : α → Fin d) :=
  {a : α // varies E l r a}

def edge (E : Finset (Fin d × Fin d)) (l r : α → Fin d)
    (a b : Active E l r) : Prop :=
  (l a.val, r b.val) ∈ E

noncomputable def extend (E : Finset (Fin d × Fin d)) (l r : α → Fin d)
    (base : α → Bool) (bits : Active E l r → Bool) (a : α) : Bool := by
  classical
  exact if h : varies E l r a then bits ⟨a, h⟩ else base a

variable {E : Finset (Fin d × Fin d)} {l r : α → Fin d}

theorem extend_active (base : α → Bool) (bits : Active E l r → Bool) (a : Active E l r) :
    extend E l r base bits a.val = bits a := by
  simp only [extend, dite_eq_left a.property]

private theorem agree_inactive {f g : α → Bool} (hf : legal E l r f) (hg : legal E l r g)
    {a : α} (ha : ¬varies E l r a) : f a = g a := by
  cases hfa : f a <;> cases hga : g a
  · rfl
  · exact (ha ⟨⟨g, hg, hga⟩, ⟨f, hf, hfa⟩⟩).elim
  · exact (ha ⟨⟨f, hf, hfa⟩, ⟨g, hg, hga⟩⟩).elim
  · rfl

theorem extend_restrict {base f : α → Bool} (hbase : legal E l r base) (hf : legal E l r f) :
    extend E l r base (fun a => f a.val) = f := by
  classical
  funext a
  by_cases h : varies E l r a
  · exact extend_active base (fun x => f x.val) (⟨a, h⟩ : Active E l r)
  · rw [extend, dite_eq_right h]
    exact agree_inactive hbase hf h

private theorem transfer_choice {f g : α → Bool} {v : Fin d}
    (agree : ∀ a, (v = l a ∨ v = r a) → f a = g a) :
    v ∈ Match.choices l r f → v ∈ Match.choices l r g := by
  intro hv
  obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp hv
  have ends : v = l a ∨ v = r a := by
    cases h : f a with
    | false => exact Or.inr (by simpa [Match.endAt, h] using hv.symm)
    | true => exact Or.inl (by simpa [Match.endAt, h] using hv.symm)
  exact Finset.mem_image.mpr ⟨a, ha, by simpa only [Match.endAt, ← agree a ends] using hv⟩

private theorem stable_membership {base f : α → Bool} (hbase : legal E l r base)
    (hf : legal E l r f) (bits : Active E l r → Bool) {v : Fin d}
    (none : ∀ a : Active E l r, ¬(v = l a.val ∨ v = r a.val)) :
    v ∈ Match.choices l r (extend E l r base bits) ↔ v ∈ Match.choices l r f := by
  have agree (a : α) (he : v = l a ∨ v = r a) : extend E l r base bits a = f a := by
    have hi : ¬varies E l r a := fun hv => none ⟨a, hv⟩ he
    rw [extend, dite_eq_right hi]
    exact agree_inactive hbase hf hi
  exact ⟨transfer_choice agree, transfer_choice (fun a h => (agree a h).symm)⟩

theorem restrict_closed (hl : Function.Injective l) (hr : Function.Injective r)
    (sep : ∀ a b, l a ≠ r b) {f : α → Bool} (hf : legal E l r f)
    (a b : Active E l r) (hab : edge E l r a b) (hb : f b.val = true) :
    f a.val = true := by
  rcases hf (l a.val, r b.val) hab with h | h
  · exact (Match.left_mem hl sep a.val f).mp h
  · have hfalse := (Match.right_mem hr sep b.val f).mp h
    rw [hb] at hfalse
    contradiction

theorem extend_legal {left : Finset (Fin d)}
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (lmem : ∀ a, l a ∈ left) (rout : ∀ a, r a ∉ left)
    (hl : Function.Injective l) (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b)
    {base : α → Bool} (hbase : legal E l r base) {bits : Active E l r → Bool}
    (closed : ∀ a b, edge E l r a b → bits b = true → bits a = true) :
    legal E l r (extend E l r base bits) := by
  classical
  intro z hz
  by_contra hUncovered
  let C := Match.choices l r (extend E l r base bits)
  have missingL : z.1 ∉ C := fun h => hUncovered (Or.inl h)
  have missingR : z.2 ∉ C := fun h => hUncovered (Or.inr h)
  have atLeft (a : Active E l r) (ha : z.1 = l a.val) : bits a = false := by
    cases h : bits a with
    | false => rfl
    | true =>
      exact (missingL (ha.symm ▸ (Match.left_mem hl sep a.val (extend E l r base bits)).mpr
        ((extend_active base bits a).trans h))).elim
  have atRight (a : Active E l r) (ha : z.2 = r a.val) : bits a = true := by
    cases h : bits a with
    | false =>
      exact (missingR (ha.symm ▸ (Match.right_mem hr sep a.val (extend E l r base bits)).mpr
        ((extend_active base bits a).trans h))).elim
    | true => rfl
  have remainsL {f : α → Bool} (hf : legal E l r f)
      (none : ¬∃ a : Active E l r, z.1 = l a.val) :
      z.1 ∈ C ↔ z.1 ∈ Match.choices l r f := by
    apply stable_membership hbase hf bits
    intro a ha
    rcases ha with h | h
    · exact none ⟨a, h⟩
    · exact rout a.val (h ▸ (shore z hz).1)
  have remainsR {f : α → Bool} (hf : legal E l r f)
      (none : ¬∃ a : Active E l r, z.2 = r a.val) :
      z.2 ∈ C ↔ z.2 ∈ Match.choices l r f := by
    apply stable_membership hbase hf bits
    intro a ha
    rcases ha with h | h
    · exact (shore z hz).2 (h.symm ▸ lmem a.val)
    · exact none ⟨a, h⟩
  by_cases exL : ∃ a : Active E l r, z.1 = l a.val
  · obtain ⟨a, ha⟩ := exL
    by_cases exR : ∃ b : Active E l r, z.2 = r b.val
    · obtain ⟨b, hb⟩ := exR
      have eab : edge E l r a b := by
        change (l a.val, r b.val) ∈ E
        have hp : (l a.val, r b.val) = z := Prod.ext ha.symm hb.symm
        rw [hp]
        exact hz
      have eq := closed a b eab (atRight b hb)
      rw [atLeft a ha] at eq
      contradiction
    · obtain ⟨f, hf, haFalse⟩ := a.property.2
      have missF : z.1 ∉ Match.choices l r f := by
        rw [ha, Match.left_mem hl sep, haFalse]
        decide
      exact missingR ((remainsR hf exR).mpr ((hf z hz).resolve_left missF))
  · by_cases exR : ∃ b : Active E l r, z.2 = r b.val
    · obtain ⟨b, hb⟩ := exR
      obtain ⟨f, hf, hbTrue⟩ := b.property.1
      have missF : z.2 ∉ Match.choices l r f := by
        rw [hb, Match.right_mem hr sep, hbTrue]
        decide
      exact missingL ((remainsL hf exL).mpr ((hf z hz).resolve_right missF))
    · rcases hbase z hz with h | h
      · exact missingL ((remainsL hbase exL).mpr h)
      · exact missingR ((remainsR hbase exR).mpr h)

theorem port_active {f g : α → Bool} (hf : legal E l r f) (hg : legal E l r g)
    {v : Fin d} (hv : v ∈ Match.choices l r f) (hn : v ∉ Match.choices l r g) :
    ∃ a : Active E l r, v = l a.val ∨ v = r a.val := by
  classical
  by_contra h
  apply hn
  apply transfer_choice _ hv
  intro a ha
  exact agree_inactive hf hg (fun hvar => h ⟨⟨a, hvar⟩, ha⟩)

end PEqualNP.Outside.L_lib_2696.ForwardBits
