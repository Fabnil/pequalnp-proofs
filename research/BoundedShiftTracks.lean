import Mathlib

namespace PEqualNP.Research.BoundedShiftTracks

/-- A retained pair of adjacent tracks forces the highest selected state of any
coherent cut, for any band and any number of retained states below the pair. -/
theorem adjacent_shift_tracks_force (sign : ℕ → ℤ) (a H T t : ℕ) (height : ℕ → ℤ)
    (zero : height 0 = 0)
    (signs : ∀ i < T, sign i = -1 ∨ sign i = 0 ∨ sign i = 1)
    (walk : ∀ i < T, height (i + 1) = height i + sign i)
    (band : ∀ i ≤ T, 0 ≤ height i ∧ height i ≤ H)
    (final : height T = H) (ht : t ≤ T)
    (label : ℕ → ℕ → Bool) (start : label 0 a = true)
    (forbidden : label T (a + H + 1) = false)
    (step : ∀ i < T, ∀ s ≤ a + H + 1, label i s = true →
      label (i + 1) (if sign i = 1 then min (s + 1) (a + H + 1)
        else if sign i = -1 then s - 1 else s) = true) :
    label t (a + (height t).toNat) = true ∧
      ∀ s : ℕ, a + (height t).toNat < s → s ≤ a + H + 1 → label t s = false := by
  have reachable : ∀ i ≤ T, label i (a + (height i).toNat) = true := by
    intro i
    induction i with
    | zero => simpa [zero] using start
    | succ i ih =>
      intro hi
      have previous := band i (by omega)
      have next := band (i + 1) hi
      have direction := walk i (by omega)
      have edge := step i (by omega) (a + (height i).toNat) (by omega) (ih (by omega))
      have same : (if sign i = 1 then min (a + (height i).toNat + 1) (a + H + 1)
          else if sign i = -1 then a + (height i).toNat - 1 else a + (height i).toNat) =
          a + (height (i + 1)).toNat := by
        rcases signs i (by omega) with h | h | h <;> simp [h] at direction ⊢ <;> omega
      rwa [same] at edge
  have rejects : ∀ r i s : ℕ, i + r = T → s ≤ a + H + 1 →
      (a : ℤ) + height i + 1 ≤ (s : ℤ) → label i s = true → False := by
    intro r
    induction r with
    | zero =>
      intro i s time hs dom selected
      have hi : i = T := by omega
      have finish : s = a + H + 1 := by rw [hi, final] at dom; omega
      simp [hi, finish, forbidden] at selected
    | succ r ih =>
      intro i s time hs dom selected
      have direction := walk i (by omega)
      have next := band (i + 1) (by omega)
      let v := if sign i = 1 then min (s + 1) (a + H + 1)
        else if sign i = -1 then s - 1 else s
      have valid : v ≤ a + H + 1 := by
        dsimp only [v]
        split
        · omega
        · split <;> omega
      have dominates : (a : ℤ) + height (i + 1) + 1 ≤ (v : ℤ) := by
        dsimp only [v]
        rcases signs i (by omega) with h | h | h <;> simp [h] at direction ⊢ <;> omega
      exact ih (i + 1) v (by omega) valid dominates (step i (by omega) s hs selected)
  refine ⟨reachable t ht, ?_⟩
  intro s above bound
  have lower := (band t ht).1
  cases selected : label t s with
  | false => rfl
  | true => exact (rejects (T - t) t s (by omega) bound (by omega) selected).elim

end PEqualNP.Research.BoundedShiftTracks

#print axioms PEqualNP.Research.BoundedShiftTracks.adjacent_shift_tracks_force
