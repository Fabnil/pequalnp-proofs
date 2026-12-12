import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

theorem OG.S802bd219ed6d1fc12ecf9d5e774cb113 :
    ∀ {V C : Type} (lit : C → V → Bool → Prop),
      let E : Sum (V × Bool) (C × Fin 3) → Sum (V × Bool) (C × Fin 3) → Prop :=
        fun x y => match x, y with
        | .inl (v,b), .inl (w,d) => v = w ∧ b ≠ d
        | .inr (c,i), .inr (h,j) => c = h ∧ j = i + 1
        | .inr (c,_), .inl (v,b) => lit c v b
        | _, _ => False
      ∀ K : Sum (V × Bool) (C × Fin 3) → Prop,
        ((∀ x y, K x → K y → ¬ E x y) ∧ (∀ x, ¬ K x → ∃ y, E x y ∧ K y)) →
        ∀ c i, ¬ K (.inr (c,i)) := by
  intro V C lit E K hk c i selected
  obtain ⟨independent, absorbs⟩ := hk
  have notNext : ¬ K (.inr (c,i+1)) := by
    intro next
    exact independent _ _ selected next ⟨rfl,rfl⟩
  obtain ⟨v, edgeNext, vSelected⟩ := absorbs (.inr (c,i+1)) notNext
  cases v with
  | inl vb =>
    obtain ⟨v,b⟩ := vb
    exact independent _ _ selected vSelected (show lit c v b from edgeNext)
  | inr cj =>
    obtain ⟨d,j⟩ := cj
    change c = d ∧ j = (i+1)+1 at edgeNext
    obtain ⟨rfl,rfl⟩ := edgeNext
    have wraps : i = ((i+1)+1)+1 := by fin_cases i <;> rfl
    exact independent _ _ vSelected selected ⟨rfl,wraps⟩
