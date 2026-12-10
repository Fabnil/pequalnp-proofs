import Mathlib

namespace PEqualNP.Research.SimpleStartEraser

def bit (value : Bool) : ℤ := if value then 1 else 0

def extra (table : ℤ → Bool) (r : ℤ) : ℤ := 1 - bit (table r)

theorem extra_bounds (table : ℤ → Bool) (r : ℤ) :
    0 ≤ extra table r ∧ extra table r ≤ 1 := by
  unfold extra bit
  cases table r <;> decide

def mark (table : ℤ → Bool) (w : ℤ) : ℤ :=
  if w < 0 then w
  else if w < 12 then 5 * (w / 3) + w % 3 + extra table (w / 3)
  else w + 8

theorem mark_displacement (table : ℤ → Bool) (w : ℤ) :
    w ≤ mark table w ∧ mark table w ≤ w + 8 := by
  have bounds := extra_bounds table (w / 3)
  unfold mark
  split_ifs <;> omega

theorem mark_strictMono (table : ℤ → Bool) : StrictMono (mark table) := by
  intro u v order
  by_cases lowV : v < 0
  · have lowU : u < 0 := by omega
    simpa [mark, lowU, lowV] using order
  · by_cases lowU : u < 0
    · have lower := (mark_displacement table v).1
      have equal : mark table u = u := by simp [mark, lowU]
      rw [equal]
      omega
    · by_cases highV : 12 ≤ v
      · have upper := (mark_displacement table u).2
        have equal : mark table v = v + 8 := by
          simp [mark, lowV, not_lt_of_ge highV]
        rw [equal]
        omega
      · have insideU : u < 12 := by omega
        have insideV : v < 12 := by omega
        have first := extra_bounds table (u / 3)
        have second := extra_bounds table (v / 3)
        simp only [mark, lowU, insideU, lowV, insideV, ite_false, ite_true]
        by_cases same : u / 3 = v / 3
        · rw [same]
          omega
        · omega

def pivot (f : ℤ → ℤ) (base : ℤ) (position : ℕ) : ℤ :=
  f ((position : ℤ) - base) + base + 10

theorem pivot_inBounds (f : ℤ → ℤ) (base : ℤ) (position width : ℕ)
    (bound : ∀ w, w - 10 ≤ f w ∧ f w ≤ w + 10) (inside : position < width) :
    0 ≤ pivot f base position ∧ pivot f base position < (width : ℤ) + 20 := by
  have localBound := bound ((position : ℤ) - base)
  unfold pivot
  omega

theorem pivot_strictMono (f : ℤ → ℤ) (base : ℤ) (ordered : StrictMono f) :
    StrictMono (pivot f base) := by
  intro left right separation
  have imageOrder := ordered (show (left : ℤ) - base < (right : ℤ) - base by omega)
  unfold pivot
  omega

def gateTable (H : Bool → Bool → Bool) (r : ℤ) : Bool :=
  H (decide (r % 2 = 1)) (decide (2 ≤ r))

theorem markedGate (H : Bool → Bool → Bool) (u v a : Bool) :
    mark (gateTable H) (3 * bit u + 6 * bit v + bit a) =
      5 * bit u + 10 * bit v + bit a + (1 - bit (H u v)) := by
  cases u <;> cases v <;> cases a <;> norm_num [mark, gateTable, extra, bit]

theorem eraseGate (H : Bool → Bool → Bool) (u v a : Bool) (correct : a = H u v) :
    mark (gateTable H) (3 * bit u + 6 * bit v + bit a) -
      10 * bit v - 5 * bit u - 1 = 0 := by
  rw [markedGate, correct]
  omega

def encodeBit (enabled a : Bool) : List Bool := [a, enabled && !a]

theorem encodeBit_zero : encodeBit false false = [false, false] := rfl

theorem encodeBit_enabled (a : Bool) :
    encodeBit true a = (if a then [true, false] else [false, true]) := by
  cases a <;> rfl

end PEqualNP.Research.SimpleStartEraser

#print axioms PEqualNP.Research.SimpleStartEraser.extra_bounds
#print axioms PEqualNP.Research.SimpleStartEraser.mark_displacement
#print axioms PEqualNP.Research.SimpleStartEraser.mark_strictMono
#print axioms PEqualNP.Research.SimpleStartEraser.pivot_inBounds
#print axioms PEqualNP.Research.SimpleStartEraser.pivot_strictMono
#print axioms PEqualNP.Research.SimpleStartEraser.markedGate
#print axioms PEqualNP.Research.SimpleStartEraser.eraseGate
#print axioms PEqualNP.Research.SimpleStartEraser.encodeBit_zero
#print axioms PEqualNP.Research.SimpleStartEraser.encodeBit_enabled
