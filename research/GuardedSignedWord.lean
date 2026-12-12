import ReversedSignedTile

namespace PEqualNP.Research.ReversedSignedTile

/-- Replace each outer sign by a forward, reverse-negated, or idle guard tile. -/
def guardedWord (outer guard : List ℤ) : List ℤ := outer.flatMap fun s => tile s guard

theorem guardedWord_sum (outer guard : List ℤ)
    (signs : ∀ s ∈ outer, IsSign s) :
    (guardedWord outer guard).sum = outer.sum * guard.sum := by
  induction outer with
  | nil => simp [guardedWord]
  | cons s rest ih =>
    have first : IsSign s := signs s (by simp)
    have restSigns : ∀ t ∈ rest, IsSign t := fun t h => signs t (by simp [h])
    change (tile s guard ++ guardedWord rest guard).sum = (s + rest.sum) * guard.sum
    rw [List.sum_append, tile_sum s first, ih restSigns, add_mul]

private theorem band_append (a b : List ℤ) (start cap : ℤ)
    (left : InBand a start cap) (right : InBand b (start + a.sum) cap) :
    InBand (a ++ b) start cap := by
  intro j hj
  by_cases h : j ≤ a.length
  · unfold height
    rw [List.take_append_of_le_length h]
    exact left j h
  · have hLength : j - a.length ≤ b.length := by
      simp only [List.length_append] at hj
      omega
    have rightBand := right (j - a.length) hLength
    unfold height at rightBand ⊢
    rw [List.take_append, List.take_of_length_le (by omega), List.sum_append, ← add_assoc]
    exact rightBand

private theorem zeroGuard_tile_band (s : ℤ) (guard : List ℤ)
    (guardBand : InBand guard 0 1) (guardZero : guard.sum = 0) :
    InBand (tile s guard) 0 1 := by
  intro j hj
  rw [tile_length] at hj
  unfold tile
  split
  · simp [height, List.take_replicate]
  · split
    · exact guardBand j hj
    · have h := guardBand (guard.length - j) (by omega)
      simpa [reverseNeg_height, guardZero] using h

/-- The outer word needs a band only when the guard is active. A zero-total guard
keeps every tile in the unit band even when the outer word leaves that band. -/
theorem guardedWord_band (outer guard : List ℤ) (start : ℤ)
    (signs : ∀ s ∈ outer, IsSign s) (guardBand : InBand guard 0 1)
    (guardBit : guard.sum = 0 ∨ guard.sum = 1)
    (outerBand : guard.sum = 1 → InBand outer start 1) :
    InBand (guardedWord outer guard) (start * guard.sum) 1 := by
  induction outer generalizing start with
  | nil =>
    intro j hj
    have emptyHeight : height (guardedWord [] guard) j = 0 := by simp [guardedWord, height]
    rw [emptyHeight, add_zero]
    rcases guardBit with zero | one
    · simp [zero]
    · simpa [one, height] using outerBand one 0 (by simp)
  | cons s rest ih =>
    have first : IsSign s := signs s (by simp)
    have restSigns : ∀ t ∈ rest, IsSign t := fun t h => signs t (by simp [h])
    have before (one : guard.sum = 1) : 0 ≤ start ∧ start ≤ 1 := by
      simpa [height] using outerBand one 0 (by simp)
    have after (one : guard.sum = 1) : 0 ≤ start + s ∧ start + s ≤ 1 := by
      simpa [height] using outerBand one 1 (by simp)
    have restOuter (one : guard.sum = 1) : InBand rest (start + s) 1 := by
      intro j hj
      simpa [height, add_assoc] using outerBand one (j + 1) (by simp; omega)
    have firstBand : InBand (tile s guard) (start * guard.sum) 1 := by
      rcases guardBit with zero | one
      · simpa [zero] using zeroGuard_tile_band s guard guardBand zero
      · have h := product_tile_band s start 1 1 guard first (by norm_num)
          (before one) (after one) guardBand (Or.inr one)
        simpa using h
    have restBand : InBand (guardedWord rest guard) ((start + s) * guard.sum) 1 :=
      ih (start + s) restSigns restOuter
    have bridge : (start + s) * guard.sum = start * guard.sum + (tile s guard).sum := by
      rw [tile_sum s first, add_mul]
    rw [bridge] at restBand
    exact band_append _ _ _ _ firstBand restBand

end PEqualNP.Research.ReversedSignedTile

#print axioms PEqualNP.Research.ReversedSignedTile.guardedWord_sum
#print axioms PEqualNP.Research.ReversedSignedTile.guardedWord_band
