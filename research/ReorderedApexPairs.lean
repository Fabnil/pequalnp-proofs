import Mathlib

namespace PEqualNP.Research.ReorderedApexPairs

def bitHeight (b : Bool) : ℤ := if b then 1 else 0

def signedDepth (odd : Bool) : ℤ := if odd then 1 else -1

/-- In forward orientation a false apex is before its base and a true apex is after it.
Odd-depth bases reverse the order. An erased pair is represented by two idle slots. -/
def placedPair (apexBit oddBase keep : Bool) : List ℤ :=
  if keep then
    if apexBit == oddBase then [signedDepth (!oddBase), signedDepth oddBase]
    else [signedDepth oddBase, signedDepth (!oddBase)]
  else [0, 0]

theorem placedPair_order (b odd keep : Bool) :
    placedPair b odd keep = if keep then (if b then [-1, 1] else [1, -1]) else [0, 0] := by
  cases b <;> cases odd <;> cases keep <;> rfl

def pairedTail (b : Bool) (pairs : List (Bool × Bool)) : List ℤ :=
  pairs.flatMap fun pair => placedPair b pair.1 pair.2

def coloredWord (b : Bool) (pairs : List (Bool × Bool)) : List ℤ :=
  bitHeight b :: pairedTail b pairs

theorem coloredWord_sum (b : Bool) (pairs : List (Bool × Bool)) :
    (coloredWord b pairs).sum = bitHeight b := by
  suffices h : (pairedTail b pairs).sum = 0 by simp [coloredWord, h]
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    change (placedPair b pair.1 pair.2 ++ pairedTail b rest).sum = 0
    rw [List.sum_append, ih, placedPair_order]
    cases b <;> cases pair.2 <;> decide

private theorem pairedTail_band (b : Bool) (pairs : List (Bool × Bool)) (j : ℕ) :
    0 ≤ bitHeight b + ((pairedTail b pairs).take j).sum ∧
      bitHeight b + ((pairedTail b pairs).take j).sum ≤ 1 := by
  induction pairs generalizing j with
  | nil => cases b <;> simp [pairedTail, bitHeight]
  | cons pair rest ih =>
    rcases pair with ⟨odd, keep⟩
    change 0 ≤ bitHeight b + ((placedPair b odd keep ++ pairedTail b rest).take j).sum ∧
      bitHeight b + ((placedPair b odd keep ++ pairedTail b rest).take j).sum ≤ 1
    rw [placedPair_order]
    cases j with
    | zero => cases b <;> simp [bitHeight]
    | succ j =>
      cases j with
      | zero => cases b <;> cases keep <;> simp [bitHeight]
      | succ j =>
        have prior := ih j
        cases b <;> cases keep <;> simpa [bitHeight, add_assoc] using prior

/-- Leading idle slots are immaterial. The distinguished root pair contributes the
apex bit, followed by zero-total pairs whose orientation is selected by that bit. -/
theorem coloredWord_band (b : Bool) (pairs : List (Bool × Bool)) (j : ℕ) :
    0 ≤ ((coloredWord b pairs).take j).sum ∧ ((coloredWord b pairs).take j).sum ≤ 1 := by
  cases j with
  | zero => simp
  | succ j => simpa [coloredWord] using pairedTail_band b pairs j

end PEqualNP.Research.ReorderedApexPairs

#print axioms PEqualNP.Research.ReorderedApexPairs.placedPair_order
#print axioms PEqualNP.Research.ReorderedApexPairs.coloredWord_sum
#print axioms PEqualNP.Research.ReorderedApexPairs.coloredWord_band
