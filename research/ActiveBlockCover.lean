import Mathlib

namespace PEqualNP.Research.ActiveBlockCover

def accumulated {β : Type*} [DecidableEq β] (kept : Finset β)
    (reset : ℕ → Finset β) : ℕ → Finset β
  | 0 => kept
  | n + 1 => accumulated kept reset n ∪ reset n

private theorem inAccumulated {β : Type*} [DecidableEq β] (kept : Finset β)
    (reset : ℕ → Finset β) (n : ℕ) (y : β)
    (member : y ∈ kept ∨ ∃ t < n, y ∈ reset t) :
    y ∈ accumulated kept reset n := by
  induction n with
  | zero =>
    rcases member with keptValue | ⟨t, bound, _⟩
    · exact keptValue
    · omega
  | succ n ih =>
    change y ∈ accumulated kept reset n ∪ reset n
    rw [Finset.mem_union]
    rcases member with keptValue | ⟨t, bound, resetValue⟩
    · exact Or.inl (ih (Or.inl keptValue))
    · by_cases same : t = n
      · exact Or.inr (same ▸ resetValue)
      · exact Or.inl (ih (Or.inr ⟨t, by omega, resetValue⟩))

private theorem accumulatedCard {β : Type*} [DecidableEq β] (kept : Finset β)
    (reset : ℕ → Finset β) (n bound : ℕ)
    (sizes : ∀ t < n, (reset t).card ≤ bound) :
    (accumulated kept reset n).card ≤ kept.card + n * bound := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    have prior := ih fun t ht => sizes t (by omega)
    have current := sizes n (by omega)
    calc
      (accumulated kept reset (n + 1)).card ≤
          (accumulated kept reset n).card + (reset n).card := Finset.card_union_le _ _
      _ ≤ kept.card + n * bound + bound := Nat.add_le_add prior current
      _ = kept.card + (n + 1) * bound := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem imageCardOfActiveResetCover {α β : Type*} [DecidableEq β]
    (starts : Finset α) (finish : α → β) (active : ℕ → α → Prop)
    (kept : Finset β) (reset : ℕ → Finset β) (n activeBound resetBound : ℕ)
    (keptSize : kept.card ≤ activeBound)
    (resetSize : ∀ t < n, (reset t).card ≤ resetBound)
    (staysActive : ∀ x ∈ starts, (∀ t < n, active t x) → finish x ∈ kept)
    (hasReset : ∀ x ∈ starts, ∀ t < n, ¬active t x → finish x ∈ reset t) :
    (starts.image finish).card ≤ activeBound + n * resetBound := by
  classical
  have covered : starts.image finish ⊆ accumulated kept reset n := by
    intro y member
    rcases Finset.mem_image.mp member with ⟨x, initial, rfl⟩
    apply inAccumulated
    by_cases allActive : ∀ t < n, active t x
    · exact Or.inl (staysActive x initial allActive)
    · push Not at allActive
      obtain ⟨t, inRange, inactive⟩ := allActive
      exact Or.inr ⟨t, inRange, hasReset x initial t inRange inactive⟩
  exact (Finset.card_le_card covered).trans
    ((accumulatedCard kept reset n resetBound resetSize).trans
      (Nat.add_le_add_right keptSize _))

end PEqualNP.Research.ActiveBlockCover

#print axioms PEqualNP.Research.ActiveBlockCover.imageCardOfActiveResetCover
