import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace PnpResearch

/-- Each all-zero rectangle contains at most one cell of a set whose pairs
have a one in at least one cross-corner. -/
theorem fooling_set_le_cover {R C : Type*} [DecidableEq R] [DecidableEq C]
    (A : R → C → Bool) (cells : Finset (R × C))
    (separated : ∀ p ∈ cells, ∀ q ∈ cells, p ≠ q →
      A p.1 q.2 = true ∨ A q.1 p.2 = true)
    (cover : List (Finset R × Finset C))
    (sound : ∀ rectangle ∈ cover, ∀ i ∈ rectangle.1, ∀ j ∈ rectangle.2, A i j = false)
    (covers : ∀ p ∈ cells, ∃ rectangle ∈ cover, p.1 ∈ rectangle.1 ∧ p.2 ∈ rectangle.2) :
    cells.card ≤ cover.length := by
  classical
  have lift (p : cells) :
      ∃ r : cover.toFinset, p.val.1 ∈ r.val.1 ∧ p.val.2 ∈ r.val.2 := by
    obtain ⟨r, hr, hp⟩ := covers p.val p.property
    exact ⟨⟨r, List.mem_toFinset.mpr hr⟩, hp⟩
  choose pick inside using lift
  have injective : Function.Injective pick := by
    intro p q h
    apply Subtype.ext
    by_contra neq
    have hp := inside p
    have hq := inside q
    rw [← h] at hq
    have mem := List.mem_toFinset.mp (pick p).property
    have hn₁ := sound (pick p).val mem p.val.1 hp.1 q.val.2 hq.2
    have hn₂ := sound (pick p).val mem q.val.1 hq.1 p.val.2 hp.2
    rcases separated p.val p.property q.val q.property neq with yes | yes
    · simp [hn₁] at yes
    · simp [hn₂] at yes
  have h : cells.card ≤ cover.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick injective
  exact h.trans (List.toFinset_card_le cover)

end PnpResearch
