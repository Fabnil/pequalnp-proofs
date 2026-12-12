import Mathlib

namespace PEqualNP.Research.ExtremalRankTerminal

open Set

theorem upward_pair_image (half gap : ℕ) (f g : ℕ → ℕ)
    (fLower : ∀ x < half - gap, f x = x)
    (gUpper : ∀ y, half - gap ≤ y → y < 2 * half → g y ∈ Ico half (2 * half))
    (gFixes : ∀ y ∈ Ico half (2 * half), g y = y) :
    g '' (f '' Iio (half - gap) ∪ Ico half (2 * half)) = g '' Iio (2 * half) := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · rw [fLower x hx]
      change x < half - gap at hx
      exact show x < 2 * half by omega
    · exact hy.2
  · rintro _ ⟨y, hy, rfl⟩
    by_cases lo : y < half - gap
    · exact ⟨y, Or.inl ⟨y, lo, fLower y lo⟩, rfl⟩
    · have hgy := gUpper y (by omega) hy
      exact ⟨g y, Or.inr hgy, gFixes (g y) hgy⟩

theorem opposite_pair_image (half gap : ℕ) (hgap : gap ≤ half) (f g : ℕ → ℕ)
    (fLower : ∀ x < half - gap, f x < half)
    (gLower : ∀ y < half, g y < half)
    (gUndo : ∀ x < half - gap, g (f x) = x)
    (gCross : ∀ y, half ≤ y → y < half + gap → g y = y - gap) :
    g '' (f '' Iio (half - gap) ∪ Ico half (2 * half)) = g '' Iio (2 * half) := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · have hf := fLower x hx
      exact show f x < 2 * half by omega
    · exact hy.2
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hi : half ≤ y
    · exact ⟨y, Or.inr ⟨hi, hy⟩, rfl⟩
    have low := gLower y (by omega)
    by_cases lo : g y < half - gap
    · exact ⟨f (g y), Or.inl ⟨g y, lo, rfl⟩, gUndo (g y) lo⟩
    · have inside : g y + gap ∈ Ico half (2 * half) :=
        ⟨by omega, by omega⟩
      refine ⟨g y + gap, Or.inr inside, ?_⟩
      rw [gCross _ inside.1 (by omega)]
      omega

theorem consecutive_image_laws {α : Type*} (letters : ℕ → α → α) (n : ℕ) (S : Set α)
    (pair : ∀ i < n, letters (i + 1) '' (letters i '' S) = letters (i + 1) '' S) :
    (List.range (n + 1)).foldl (fun X i => letters i '' X) S = letters n '' S := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      rw [ih (fun i hi => pair i (by omega))]
      simpa using pair n (by omega)

#print axioms upward_pair_image
#print axioms opposite_pair_image
#print axioms consecutive_image_laws

end PEqualNP.Research.ExtremalRankTerminal
