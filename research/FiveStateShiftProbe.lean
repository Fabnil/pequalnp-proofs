import Mathlib

namespace PEqualNP.Research.FiveStateShiftProbe

/-- On five states, two adjacent protected tracks force the largest
selected state in every coherent cut to equal the signed height. -/
theorem signed_height_forced (up : ℕ → Bool) (T t : ℕ) (height : ℕ → ℤ)
    (zero : height 0 = 0)
    (walk : ∀ i < T, height (i + 1) = height i + if up i then 1 else -1)
    (band : ∀ i ≤ T, 0 ≤ height i ∧ height i ≤ 3)
    (final : height T = 3) (ht : t ≤ T)
    (label : ℕ → ℕ → Bool) (start : label 0 0 = true)
    (forbidden : label T 4 = false)
    (step : ∀ i < T, ∀ s ≤ 4, label i s = true →
      label (i + 1) (if up i then min (s + 1) 4 else s - 1) = true) :
    label t (height t).toNat = true ∧
      ∀ s : ℕ, s ≤ 4 → height t < (s : ℤ) → label t s = false := by
  have reachable : ∀ i ≤ T, label i (height i).toNat = true := by
    intro i
    induction i with
    | zero => simpa [zero] using start
    | succ i ih =>
      intro hi
      have previous := band i (by omega)
      have next := band (i + 1) hi
      have direction := walk i (by omega)
      have edge := step i (by omega) (height i).toNat (by omega) (ih (by omega))
      have same : (if up i then min ((height i).toNat + 1) 4 else (height i).toNat - 1) =
          (height (i + 1)).toNat := by
        cases letter : up i <;> simp only [letter, Bool.false_eq_true, ite_false, ite_true]
          at direction ⊢ <;> omega
      rwa [same] at edge
  have rejects : ∀ r i s : ℕ, i + r = T → s ≤ 4 → height i + 1 ≤ (s : ℤ) →
      label i s = true → False := by
    intro r
    induction r with
    | zero =>
      intro i s time hs dom selected
      have hi : i = T := by omega
      have finish : s = 4 := by rw [hi, final] at dom; omega
      simp [hi, finish, forbidden] at selected
    | succ r ih =>
      intro i s time hs dom selected
      have direction := walk i (by omega)
      have next := band (i + 1) (by omega)
      let v := if up i then min (s + 1) 4 else s - 1
      have valid : v ≤ 4 := by
        dsimp only [v]
        split <;> omega
      have dominates : height (i + 1) + 1 ≤ (v : ℤ) := by
        dsimp only [v]
        cases letter : up i <;> simp only [letter, Bool.false_eq_true, ite_false, ite_true]
          at direction ⊢ <;> omega
      exact ih (i + 1) v (by omega) valid dominates (step i (by omega) s hs selected)
  refine ⟨reachable t ht, ?_⟩
  intro s bound above
  cases selected : label t s with
  | false => rfl
  | true => exact (rejects (T - t) t s (by omega) bound (by omega) selected).elim

end PEqualNP.Research.FiveStateShiftProbe

#print axioms PEqualNP.Research.FiveStateShiftProbe.signed_height_forced
