import Mathlib.Data.Fin.Basic

theorem OG.Sa173b5929388d8e5ad6b6d57c7de583b :
    ∀ {V C : Type} (lit : C → V → Bool → Prop),
      let E : Sum (V × Bool) (C × Fin 3) → Sum (V × Bool) (C × Fin 3) → Prop :=
        fun x y => match x, y with
        | .inl (v,b), .inl (w,d) => v = w ∧ b ≠ d
        | .inr (c,i), .inr (h,j) => c = h ∧ j = i + 1
        | .inr (c,_), .inl (v,b) => lit c v b
        | _, _ => False
      ∀ K : Sum (V × Bool) (C × Fin 3) → Prop,
        ((∀ x y, K x → K y → ¬ E x y) ∧ (∀ x, ¬ K x → ∃ y, E x y ∧ K y)) →
        ∃ a : V → Bool, ∀ c, ∃ v, lit c v (a v) := by
  classical
  intro V C lit E K hK
  obtain ⟨hInd, hAbs⟩ := hK
  have hex : ∀ v : V, ∃ b : Bool, K (.inl (v,b)) := by
    intro v
    by_cases hb : K (.inl (v,false))
    · exact ⟨false, hb⟩
    · obtain ⟨y, he, hy⟩ := hAbs _ hb
      cases y with
      | inl p =>
        obtain ⟨w,d⟩ := p
        change v = w ∧ false ≠ d at he
        obtain ⟨rfl, _⟩ := he
        exact ⟨d, hy⟩
      | inr p => exact False.elim he
  let a : V → Bool := fun v => Classical.choose (hex v)
  have ha (v : V) : K (.inl (v,a v)) := Classical.choose_spec (hex v)
  have hab (v : V) (b : Bool) (hb : K (.inl (v,b))) : b = a v := by
    by_contra h
    exact hInd _ _ hb (ha v) ⟨rfl, h⟩
  refine ⟨a, ?_⟩
  intro c
  by_contra h
  have hn (i : Fin 3) (hi : ¬ K (.inr (c,i))) : K (.inr (c,i+1)) := by
    obtain ⟨y, he, hy⟩ := hAbs _ hi
    cases y with
    | inl p =>
      obtain ⟨v,b⟩ := p
      change lit c v b at he
      exact False.elim (h ⟨v, hab v b hy ▸ he⟩)
    | inr p =>
      obtain ⟨d,j⟩ := p
      change c = d ∧ j = i + 1 at he
      obtain ⟨rfl,rfl⟩ := he
      exact hy
  have ni (i : Fin 3) (hi : K (.inr (c,i))) : ¬ K (.inr (c,i+1)) := by
    intro hj
    exact hInd _ _ hi hj ⟨rfl,rfl⟩
  by_cases h0 : K (.inr (c,0))
  · have h1 : ¬ K (.inr (c,1)) := ni 0 h0
    have h2 : K (.inr (c,2)) := hn 1 h1
    exact ni 2 h2 h0
  · have h1 : K (.inr (c,1)) := hn 0 h0
    have h2 : ¬ K (.inr (c,2)) := ni 1 h1
    exact h0 (hn 2 h2)
