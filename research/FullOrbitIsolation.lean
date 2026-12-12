import Mathlib

namespace PEqualNP.Research.FullOrbitIsolation

/-- An orbit avoids the designated component if its initial point does. If every
other component covers at most one orbit position, fewer such components than
positions cannot make the whole orbit marked. -/
theorem all_shifts_iff_mem {Point Shift Component : Type*} [Finite Component]
    (shift : Shift → Point → Point) (own : Set Point) (other : Component → Set Point)
    (strict : Nat.card Component < Nat.card Shift)
    (preserves : ∀ s y, shift s y ∈ own ↔ y ∈ own)
    (atMostOne : ∀ c y s t, shift s y ∈ other c → shift t y ∈ other c → s = t)
    (y : Point) : (∀ s, shift s y ∈ own ∪ ⋃ c, other c) ↔ y ∈ own := by
  classical
  constructor
  · intro allMarked
    by_contra outside
    have covered (s : Shift) : ∃ c, shift s y ∈ other c := by
      rcases allMarked s with inside | rest
      · exact (outside ((preserves s y).mp inside)).elim
      · exact Set.mem_iUnion.mp rest
    let chosen (s : Shift) : Component := Classical.choose (covered s)
    have chosenCovers (s : Shift) : shift s y ∈ other (chosen s) :=
      Classical.choose_spec (covered s)
    have distinct : Function.Injective chosen := by
      intro s t same
      have ht := chosenCovers t
      rw [← same] at ht
      exact atMostOne (chosen s) y s t (chosenCovers s) ht
    exact (not_lt_of_ge (Nat.card_le_card_of_injective chosen distinct)) strict
  · intro marked s
    exact Or.inl ((preserves s y).mpr marked)

end PEqualNP.Research.FullOrbitIsolation

#print axioms PEqualNP.Research.FullOrbitIsolation.all_shifts_iff_mem
