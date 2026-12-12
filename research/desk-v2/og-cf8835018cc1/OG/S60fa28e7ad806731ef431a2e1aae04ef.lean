import Mathlib.Data.Fin.Basic

theorem OG.S60fa28e7ad806731ef431a2e1aae04ef :
    ∀ {V C : Type} (lit : C → V → Bool → Prop),
      let E : Sum (V × Bool) (C × Fin 3) → Sum (V × Bool) (C × Fin 3) → Prop :=
        fun x y => match x, y with
        | .inl (v,b), .inl (w,d) => v = w ∧ b ≠ d
        | .inr (c,i), .inr (h,j) => c = h ∧ j = i + 1
        | .inr (c,_), .inl (v,b) => lit c v b
        | _, _ => False
      ∀ a : V → Bool, (∀ c, ∃ v, lit c v (a v)) →
        let K : Sum (V × Bool) (C × Fin 3) → Prop := fun x => match x with
          | .inl (v,b) => b = a v
          | .inr _ => False
        (∀ x y, K x → K y → ¬ E x y) ∧
          (∀ x, ¬ K x → ∃ y, E x y ∧ K y) := by
  intro V C lit E a ha K
  constructor
  · intro x y hx hy
    cases x with
    | inr t => exact False.elim hx
    | inl x =>
      obtain ⟨v, b⟩ := x
      cases y with
      | inr t => exact False.elim hy
      | inl y =>
        obtain ⟨w, d⟩ := y
        change b = a v at hx
        change d = a w at hy
        intro he
        change v = w ∧ b ≠ d at he
        obtain ⟨rfl, h⟩ := he
        exact h (hx.trans hy.symm)
  · intro x hx
    cases x with
    | inl x =>
      obtain ⟨v, b⟩ := x
      change b ≠ a v at hx
      exact ⟨.inl (v, a v), ⟨rfl, hx⟩, rfl⟩
    | inr x =>
      obtain ⟨c, i⟩ := x
      obtain ⟨v, hv⟩ := ha c
      exact ⟨.inl (v, a v), hv, rfl⟩
