import Mathlib

namespace PEqualNP.Research.UniqueWitnessCutComparison

def up (state : ℕ) : ℕ := min (state + 1) 3

def down (state : ℕ) : ℕ := state - 1

def block (hasWitness : Bool) (state : ℕ) : ℕ :=
  if hasWitness then down (up state) else state

def runBlocks : List Bool → ℕ → ℕ
  | [], state => state
  | hit :: rest, state => runBlocks rest (block hit state)

theorem block_fixes_anchors (hit : Bool) :
    block hit 1 = 1 ∧ block hit 2 = 2 := by
  cases hit <;> decide

private theorem inside_block (hit : Bool) {state : ℕ} (valid : state ≤ 3) :
    block hit state ≤ 3 := by
  interval_cases state <;> cases hit <;> decide

private theorem up_block (hit : Bool) {state : ℕ} (valid : state ≤ 3) :
    up (block hit state) = up state := by
  interval_cases state <;> cases hit <;> decide

/-- The final ramp absorbs every full unique-witness row on the four states. -/
theorem completed_product (hits : List Bool) {state : ℕ} (valid : state ≤ 3) :
    up (runBlocks hits state) = up state := by
  induction hits generalizing state with
  | nil => rfl
  | cons hit rest ih =>
      exact (ih (inside_block hit valid)).trans (up_block hit valid)

private theorem propagate (label : ℕ → Bool) (start length : ℕ)
    (initial : label start = true)
    (edges : ∀ i < length, label (start + i) = true → label (start + i + 1) = true) :
    label (start + length) = true := by
  induction length with
  | zero => simpa using initial
  | succ length ih =>
      have previous := ih (fun i inside => edges i (by omega))
      exact edges length (by omega) previous

/-- With a single nonidentity slot, every coherent choice of boundary labels
is the inverse comparison, even without a monotonicity assumption on labels. -/
theorem unique_drop_comparison (label : ℕ → Bool) (horizon witness : ℕ)
    (inside : witness < horizon) (initial : label 0 = true)
    (terminal : label horizon = false)
    (edges : ∀ i < horizon, i ≠ witness → label i = true → label (i + 1) = true)
    (query : ℕ) (valid : query ≤ horizon) :
    label query = decide (query ≤ witness) := by
  by_cases early : query ≤ witness
  · have on := propagate label 0 query initial (fun i smaller previous => by
      simpa using edges i (by omega) (by omega) (by simpa using previous))
    simpa [early] using on
  · have off : label query = false := by
      cases h : label query with
      | false => rfl
      | true =>
          have atEnd := propagate label query (horizon - query) h
            (fun i smaller previous => edges (query + i) (by omega) (by omega) previous)
          have heq : query + (horizon - query) = horizon := by omega
          rw [heq, terminal] at atEnd
          contradiction
    simp [off, early]

end PEqualNP.Research.UniqueWitnessCutComparison

#print axioms PEqualNP.Research.UniqueWitnessCutComparison.completed_product
#print axioms PEqualNP.Research.UniqueWitnessCutComparison.unique_drop_comparison
