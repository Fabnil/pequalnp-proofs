import Mathlib

namespace PEqualNP.Research.OrderedSparseComposition

/-- The domain edges lost by an order-preserving nonexpansive map. -/
def flatEdges (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun x => f (x + 1) = f x)

theorem value_add_flat_card (f : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, f (i + 1) = f i ∨ f (i + 1) = f i + 1) :
    f n + (flatEdges f n).card = f 0 + n := by
  induction n with
  | zero => simp [flatEdges, Finset.filter_empty]
  | succ n ih =>
    have prior := ih (fun i hi => step i (by omega))
    have stepN := step n (by omega)
    unfold flatEdges at prior ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases flat : f (n + 1) = f n
    · simp only [flat, ite_true]
      rw [Finset.card_insert_of_notMem]
      · omega
      · simp
    · simp only [flat, ite_false]
      omega

/-- Composition preserves an earlier flat and can erase an earlier nonflat
edge only by deleting its corresponding image edge. -/
theorem flat_comp_iff (f g : ℕ → ℕ) (x : ℕ)
    (step : g (x + 1) = g x ∨ g (x + 1) = g x + 1) :
    f (g (x + 1)) = f (g x) ↔
      g (x + 1) = g x ∨ f (g x + 1) = f (g x) := by
  rcases step with flat | nonflat
  · simp [flat]
  · simp [nonflat]

/-- An edge of the interval image has exactly one nonflat preimage. -/
theorem existsUnique_live_preimage (g : ℕ → ℕ) (n y : ℕ)
    (mono : Monotone g) (step : ∀ i < n, g (i + 1) ≤ g i + 1)
    (inImage : g 0 ≤ y ∧ y < g n) :
    ∃! x, x < n ∧ g x = y ∧ g (x + 1) = y + 1 := by
  have existsEdge : ∃ x, x < n ∧ g x = y ∧ g (x + 1) = y + 1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases below : y < g n
      · obtain ⟨x, hx, heq, hnext⟩ := ih (fun i hi => step i (by omega)) ⟨inImage.1, below⟩
        exact ⟨x, by omega, heq, hnext⟩
      · have hstep := step n (by omega)
        exact ⟨n, by omega, by omega, by omega⟩
  obtain ⟨x, hx⟩ := existsEdge
  refine ⟨x, hx, fun z hz => ?_⟩
  by_contra! neq
  rcases lt_or_gt_of_ne neq with left | right
  · have h := mono (show z + 1 ≤ x by omega)
    omega
  · have h := mono (show x + 1 ≤ z by omega)
    omega

end PEqualNP.Research.OrderedSparseComposition

#print axioms PEqualNP.Research.OrderedSparseComposition.value_add_flat_card
#print axioms PEqualNP.Research.OrderedSparseComposition.flat_comp_iff
#print axioms PEqualNP.Research.OrderedSparseComposition.existsUnique_live_preimage
