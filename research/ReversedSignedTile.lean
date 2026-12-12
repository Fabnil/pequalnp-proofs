import Mathlib

namespace PEqualNP.Research.ReversedSignedTile

def height (word : List ℤ) (j : ℕ) : ℤ := (word.take j).sum

def reverseNeg (word : List ℤ) : List ℤ := word.reverse.map Neg.neg

private theorem neg_sum (word : List ℤ) : (word.map Neg.neg).sum = -word.sum := by
  induction word with
  | nil => simp
  | cons a tail ih => simp [ih, add_comm]

theorem reverseNeg_height (word : List ℤ) (j : ℕ) :
    height (reverseNeg word) j = height word (word.length - j) - word.sum := by
  have hs := congrArg List.sum (List.take_append_drop (word.length - j) word)
  rw [List.sum_append] at hs
  unfold height reverseNeg
  rw [← List.map_take, List.take_reverse, neg_sum, List.sum_reverse]
  omega

def tile (sign : ℤ) (word : List ℤ) : List ℤ :=
  if sign = 0 then List.replicate word.length 0
  else if sign = 1 then word
  else reverseNeg word

def IsSign (sign : ℤ) : Prop := sign = -1 ∨ sign = 0 ∨ sign = 1

def InBand (word : List ℤ) (start cap : ℤ) : Prop :=
  ∀ j ≤ word.length, 0 ≤ start + height word j ∧ start + height word j ≤ cap

theorem tile_sum (s : ℤ) (hs : IsSign s) (word : List ℤ) :
    (tile s word).sum = s * word.sum := by
  rcases hs with hs | hs | hs <;> subst s <;> simp [tile, reverseNeg, neg_sum]

theorem tile_length (s : ℤ) (word : List ℤ) : (tile s word).length = word.length := by
  unfold tile
  split
  · simp
  · split <;> simp [reverseNeg]

/-- A signed slot tiles a bit-band walk without any extra span in the span-one case. -/
theorem product_tile_band (s start A B : ℤ) (word : List ℤ)
    (hs : IsSign s) (hB : 1 ≤ B)
    (before : 0 ≤ start ∧ start ≤ A) (after : 0 ≤ start+s ∧ start+s ≤ A)
    (inside : InBand word 0 B) (bit : word.sum = 0 ∨ word.sum = 1) :
    InBand (tile s word) (start * word.sum) (A+B-1) := by
  intro j hj
  rw [tile_length] at hj
  rcases hs with hs | hs | hs
  · subst s
    have h := inside (word.length-j) (by omega)
    simp only [tile, Int.reduceNeg, Int.reduceEq, ↓reduceIte, reverseNeg_height]
    rcases bit with b | b <;> rw [b] <;> simp only [mul_zero, mul_one, zero_add] <;> omega
  · subst s
    unfold height
    simp [tile, List.take_replicate]
    rcases bit with b | b <;> rw [b] <;> simp only [mul_zero, mul_one] <;> omega
  · subst s
    have h := inside j hj
    simp only [tile, Int.reduceEq, ↓reduceIte]
    rcases bit with b | b <;> rw [b] <;> simp only [mul_zero, mul_one, zero_add] <;> omega

/-- A bit tile with known start and finish heights can cost one extra unit when inactive. -/
theorem virtual_slot_realization (s start B : ℤ) (word : List ℤ)
    (hs : IsSign s) (hB : 0 ≤ B)
    (before : 0 ≤ start ∧ start ≤ 1)
    (after : 0 ≤ start+s*word.sum ∧ start+s*word.sum ≤ 1)
    (inside : InBand word 0 B) :
    InBand (tile s word) start (B+1) := by
  intro j hj
  rw [tile_length] at hj
  rcases hs with hs | hs | hs
  · subst s
    have h := inside (word.length-j) (by omega)
    simp only [tile, Int.reduceNeg, Int.reduceEq, ↓reduceIte, reverseNeg_height]
    omega
  · subst s
    unfold height
    simp [tile, List.take_replicate]
    omega
  · subst s
    have h := inside j hj
    simp only [tile, Int.reduceEq, ↓reduceIte]
    omega

end PEqualNP.Research.ReversedSignedTile

#print axioms PEqualNP.Research.ReversedSignedTile.reverseNeg_height
#print axioms PEqualNP.Research.ReversedSignedTile.tile_sum
#print axioms PEqualNP.Research.ReversedSignedTile.product_tile_band
#print axioms PEqualNP.Research.ReversedSignedTile.virtual_slot_realization
