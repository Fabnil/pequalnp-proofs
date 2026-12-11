import Mathlib

/-! Routing a contiguous bank through rows whose child `i` reads parents `i` and `i+1`. -/

namespace PyramidRouting

abbrev Row (α : Type*) := ℕ → α

/-- One programmable row of a pyramid. -/
def nextRow {α : Type*} (gate : ℕ → α → α → α) (row : Row α) : Row α :=
  fun i => gate i (row i) (row (i + 1))

/-- The register at offset `j` in a bank starting at `L`. -/
def register {α : Type*} (row : Row α) (L j : ℕ) : α := row (L + j)

/-- Use the operation at the left register of the selected pair. Copy from the left elsewhere. -/
def leftStep {α : Type*} (L k : ℕ) (op : α → α → α) (row : Row α) : Row α :=
  nextRow (fun i a b => if i = L + k then op a b else a) row

/-- Use the operation at the shifted right register. Copy from the right elsewhere. -/
def rightStep {α : Type*} (L k : ℕ) (op : α → α → α) (row : Row α) : Row α :=
  nextRow (fun i a b => if i = L + k then op a b else b) row

/-- A same-position bank replaces register `k` and preserves all other registers. -/
theorem left_step_register {α : Type*} (L k j : ℕ) (op : α → α → α) (row : Row α) :
    register (leftStep L k op row) L j =
      if j = k then op (register row L k) (register row L (k + 1)) else register row L j := by
  by_cases h : j = k
  · subst j
    simp [register, leftStep, nextRow, Nat.add_assoc]
  · simp [register, leftStep, nextRow, h]

/-- A bank shifted one cell left replaces register `k+1` and preserves all other registers. -/
theorem right_step_register {α : Type*} (L k j : ℕ) (hL : 1 ≤ L)
    (op : α → α → α) (row : Row α) :
    register (rightStep L k op row) (L - 1) j =
      if j = k + 1 then op (register row L k) (register row L (k + 1)) else register row L j := by
  have parent : L - 1 + j + 1 = L + j := by omega
  by_cases h : j = k + 1
  · subst j
    have child : L - 1 + (k + 1) = L + k := by omega
    simp [register, rightStep, nextRow, child, Nat.add_assoc]
  · have child : L - 1 + j ≠ L + k := by omega
    simp [register, rightStep, nextRow, child, parent, h]

/-- Children of a genuine finite pyramid row read the same two addresses as `nextRow`. -/
def finiteStep {α : Type*} {width : ℕ} (gate : ℕ → α → α → α)
    (row : Fin (width + 1) → α) (i : Fin width) : α :=
  gate i.val (row i.castSucc) (row i.succ)

theorem finite_step_agrees {α : Type*} {width : ℕ} (gate : ℕ → α → α → α)
    (row : Row α) (i : Fin width) :
    finiteStep gate (fun j : Fin (width + 1) => row j.val) i = nextRow gate row i.val := rfl

/-- The unshifted bank requires one available cell of right padding. -/
theorem left_step_fits {width L count j : ℕ} (padding : L + count + 1 ≤ width)
    (hj : j < count) : L + j < width - 1 ∧ L + j + 1 < width := by
  omega

/-- The shifted bank fits whenever the old bank fits and has left padding. -/
theorem right_step_fits {width L count j : ℕ} (hL : 1 ≤ L) (fits : L + count ≤ width)
    (hj : j < count) : L - 1 + j < width - 1 ∧ L - 1 + j + 1 < width := by
  omega

/-- Two same-position stages and one shifted stage consume one cell of left padding
and two cells of right padding. The row widths before the stages are `width`, `width-1`,
and `width-2`. -/
theorem three_swap_stages_fit {width L count : ℕ} (hL : 1 ≤ L)
    (padding : L + count + 2 ≤ width) :
    L + count + 1 ≤ width ∧ L + count ≤ width - 1 ∧
    (L - 1) + count + 1 ≤ width - 2 := by
  omega

def swapStep (L k : ℕ) (row : Row Bool) : Row Bool :=
  leftStep (L - 1) k Bool.xor (rightStep L k Bool.xor (leftStep L k Bool.xor row))

/-- The left, shifted-right, left sequence exchanges a pair and shifts the bank once. -/
theorem swap_step_register (L k j : ℕ) (hL : 1 ≤ L) (row : Row Bool) :
    register (swapStep L k row) (L - 1) j =
      if j = k then register row L (k + 1)
      else if j = k + 1 then register row L k else register row L j := by
  simp only [swapStep, left_step_register, right_step_register L _ _ hL]
  by_cases hj : j = k
  · cases ha : register row L k <;> cases hb : register row L (k + 1) <;>
      simp_all
  · by_cases hk : j = k + 1
    · cases ha : register row L k <;> cases hb : register row L (k + 1) <;>
        simp_all
    · simp [hj, hk]

end PyramidRouting
