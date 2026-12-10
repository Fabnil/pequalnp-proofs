import Mathlib

namespace PEqualNP.Research.ReversedFlagCutoff

theorem masked_before_sentinel {n : ℕ} (mask y : Fin n → Bool) (j : Fin n)
    (zero : y j = false) (lower : ∀ i : Fin n, i < j → y i = true) :
    (∃ i : Fin n, (mask i ^^ y i) = false ∧ (mask i ^^ true) = true ∧
      ∀ k : Fin n, k < i → (mask k ^^ y k) = (mask k ^^ true)) ↔ mask j = false := by
  constructor
  · rintro ⟨i, left, right, agree⟩
    rcases lt_trichotomy i j with earlier | rfl | later
    · have same : (mask i ^^ y i) = (mask i ^^ true) := by rw [lower i earlier]
      rw [left, right] at same
      contradiction
    · simpa [zero] using left
    · have same := agree j later
      cases h : mask j <;> simp [h, zero] at same
  · intro bit
    exact ⟨j, by simp [bit, zero], by simp [bit], fun k hk => by rw [lower k hk]⟩

end PEqualNP.Research.ReversedFlagCutoff

#print axioms PEqualNP.Research.ReversedFlagCutoff.masked_before_sentinel
