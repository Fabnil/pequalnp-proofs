import Mathlib

namespace OG

theorem S74181f537597a54780322ee1d852cb87 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (C : Finset (Fin n)),
      (∀ u v : Fin n, adj u v = true → u ∈ C ∨ v ∈ C) →
      let A := (fun a b : Fin n × Bool =>
        ((!a.2 && b.2 && decide (a.1 = b.1)) || (a.2 && !b.2 && adj a.1 b.1)) = true)
      let r := fun a : Fin n × Bool =>
        if a.1 ∈ C then (if a.2 then 0 else 3 : ℕ) else (if a.2 then 2 else 1)
      ∀ a b, A a b → ¬ (a.1 ∈ C ∧ a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) → r a < r b := by
  intro n adj C covers
  dsimp only
  rintro ⟨u, left⟩ ⟨v, right⟩
  cases left <;> cases right
  · simp
  · simp
    intro same untouched
    subst v
    by_cases member : u ∈ C <;> simp_all
  · simp
    intro edge
    rcases covers u v edge with hu | hv
    · by_cases hv : v ∈ C <;> simp [hu, hv]
    · by_cases hu : u ∈ C <;> simp [hu, hv]
  · simp

end OG
