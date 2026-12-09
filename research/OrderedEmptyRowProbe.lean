import Mathlib

namespace PEqualNP.Research.OrderedEmptyRowProbe

def deleteBelowProbe (a x : ℤ) : ℤ :=
  if a ≤ x then x - 1 else x

def raiseToProbe (a x : ℤ) : ℤ :=
  deleteBelowProbe a x + 1

def prefixRow (a : ℤ) (count : ℕ) (x : ℤ) : ℤ :=
  raiseToProbe a (x + count) - count

def suffixRow (a : ℤ) (count : ℕ) (x : ℤ) : ℤ :=
  deleteBelowProbe a (x - count) + count

def scan (row : ℕ → ℤ → ℤ) : List ℕ → ℤ → ℤ
  | [], x => x
  | n :: rest, x => scan row rest (row n x)

/-- Writing occurs precisely on zero counts. The already-written anchor is fixed. -/
theorem prefixRow_anchors (a : ℤ) (count : ℕ) :
    prefixRow a count (a - 1) = (if count = 0 then a else a - 1) ∧
      prefixRow a count a = a := by
  constructor <;> unfold prefixRow raiseToProbe deleteBelowProbe <;>
    split_ifs <;> omega

/-- Clipping the upper anchor occurs precisely on zero counts. -/
theorem suffixRow_anchors (a : ℤ) (count : ℕ) :
    suffixRow a count (a - 1) = a - 1 ∧
      suffixRow a count a = (if count = 0 then a - 1 else a) := by
  constructor <;> unfold suffixRow deleteBelowProbe <;>
    split_ifs <;> omega

theorem prefixScan_anchors (a : ℤ) (counts : List ℕ) :
    scan (prefixRow a) counts (a - 1) = (if 0 ∈ counts then a else a - 1) ∧
      scan (prefixRow a) counts a = a := by
  induction counts with
  | nil => simp [scan]
  | cons n rest ih =>
    obtain ⟨hlo, hhi⟩ := prefixRow_anchors a n
    constructor
    · rw [scan, hlo]
      by_cases hn : n = 0
      · simp [hn, ih.2]
      · have hn' : 0 ≠ n := Ne.symm hn
        simp [hn, hn', ih.1]
    · rw [scan, hhi, ih.2]

theorem suffixScan_anchors (a : ℤ) (counts : List ℕ) :
    scan (suffixRow a) counts (a - 1) = a - 1 ∧
      scan (suffixRow a) counts a = (if 0 ∈ counts then a - 1 else a) := by
  induction counts with
  | nil => simp [scan]
  | cons n rest ih =>
    obtain ⟨hlo, hhi⟩ := suffixRow_anchors a n
    constructor
    · rw [scan, hlo, ih.1]
    · rw [scan, hhi]
      by_cases hn : n = 0
      · simp [hn, ih.1]
      · have hn' : 0 ≠ n := Ne.symm hn
        simp [hn, hn', ih.2]

/-- Before the final top ramp the real start is always on the lower anchor. -/
theorem start_safe (a : ℤ) (counts : List ℕ) :
    scan (suffixRow a) counts (scan (prefixRow a) counts (a - 1)) = a - 1 := by
  rw [(prefixScan_anchors a counts).1]
  by_cases h : 0 ∈ counts
  · simp [h, (suffixScan_anchors a counts).2]
  · simp [h, (suffixScan_anchors a counts).1]

end PEqualNP.Research.OrderedEmptyRowProbe

#print axioms PEqualNP.Research.OrderedEmptyRowProbe.prefixRow_anchors
#print axioms PEqualNP.Research.OrderedEmptyRowProbe.suffixRow_anchors
#print axioms PEqualNP.Research.OrderedEmptyRowProbe.prefixScan_anchors
#print axioms PEqualNP.Research.OrderedEmptyRowProbe.suffixScan_anchors
#print axioms PEqualNP.Research.OrderedEmptyRowProbe.start_safe
