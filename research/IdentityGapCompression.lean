import Mathlib
import WidthThreeSuffixSelector
import OrderedQuantifierAccumulator

namespace IdentityGapCompression

/-- Fixing the low field leaves either the same high field or one borrow. -/
theorem subtract_fixed_low (u B v c : ℕ) (hc : c < B)
    (valid : c ≤ B * u + v) :
    B * u + v - c = if c ≤ v then B * u + (v - c) else B * (u - 1) + (B + v - c) := by
  split
  · omega
  · have hu : 0 < u := by
      by_contra! h
      have zero : u = 0 := by omega
      subst u
      simp at valid
      contradiction
    have expand : B * u = B * (u - 1) + B := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega

/-- On the cube with least significant one at `j`, predecessor copies the higher bits. -/
theorem predecessor_bit_on_cube (hi j i : ℕ) :
    (2 ^ (j + 1) * hi + 2 ^ j - 1).testBit i =
      if i ≤ j then decide (i < j) else (2 ^ (j + 1) * hi + 2 ^ j).testBit i := by
  have positive : 0 < 2 ^ j := Nat.two_pow_pos j
  have little : 2 ^ j < 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
  have little' : 2 ^ j - 1 < 2 ^ (j + 1) := by omega
  have rearrange : 2 ^ (j + 1) * hi + 2 ^ j - 1 = 2 ^ (j + 1) * hi + (2 ^ j - 1) := by
    omega
  rw [rearrange, Nat.testBit_two_pow_mul_add hi little', Nat.testBit_two_pow_mul_add hi little]
  by_cases h : i ≤ j
  · simp [h, show i < j + 1 by omega]
  · simp [h, show ¬ i < j + 1 by omega]

open WidthThreeSuffixSelector

def threeLetters : Finset Letter := {.a011, .a022, .a002}

theorem only_bad_pair (a b : Letter) (ha : a ∈ threeLetters) (hb : b ∈ threeLetters) :
    badPair a b = true ↔ a = .a011 ∧ b = .a002 := by
  have tables : ∀ a b : Letter, a ∈ threeLetters → b ∈ threeLetters →
      (badPair a b = true ↔ a = .a011 ∧ b = .a002) := by decide
  exact tables a b ha hb

theorem clause_blocks_rank_one (rows : LexReplay.Rows) :
    OneImage (LexReplay.lowerPass rows) ↔ ∃ flags ∈ rows, flags.any id = false := by
  have good : LexReplay.blockGood rows = true ↔ ∃ flags ∈ rows, flags.any id = false := by
    simp [LexReplay.blockGood, LexReplay.good]
  rw [← good, oneImage_iff_endpoints, (LexReplay.lowerPass_result rows).2,
    (LexReplay.lowerPass_result rows).1]
  cases LexReplay.blockGood rows <;> decide

def interleavedBlock (row : Bool × Bool) : List Letter :=
  [if row.1 then .a011 else .a022, if row.2 then .a002 else .a022]

theorem interleavedBlock_zero (row : Bool × Bool) : run (interleavedBlock row) 0 = 0 := by
  rcases row with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem interleavedBlock_two (row : Bool × Bool) :
    run (interleavedBlock row) 2 = if row.1 && row.2 then 0 else 2 := by
  rcases row with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem interleaved_zero (rows : List (Bool × Bool)) :
    run (rows.flatMap interleavedBlock) 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simpa [run_append, interleavedBlock_zero] using ih

theorem interleaved_two (rows : List (Bool × Bool)) :
    run (rows.flatMap interleavedBlock) 2 = if rows.any (fun x => x.1 && x.2) then 0 else 2 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨a, b⟩
    cases a <;> cases b <;> simp [run_append, interleavedBlock_two, ih, interleaved_zero]

theorem interleaved_rank_one (rows : List (Bool × Bool)) :
    OneImage (rows.flatMap interleavedBlock) ↔ ∃ row ∈ rows, row.1 = true ∧ row.2 = true := by
  have presence : rows.any (fun x => x.1 && x.2) = true ↔
      ∃ row ∈ rows, row.1 = true ∧ row.2 = true := by simp
  rw [← presence, oneImage_iff_endpoints, interleaved_zero, interleaved_two]
  cases rows.any (fun x => x.1 && x.2) <;> decide

open PEqualNP.ResolutionCover.OrderedQuantifierAccumulator

theorem innermost_representative (prior : List Bool) (n₁ n₂ : Bool) :
    flipAt (prior ++ [n₁, n₂]) (prior.length + 1) = prior ++ [n₁, !n₂] := by
  induction prior with
  | nil => rfl
  | cons b rest ih => simpa [flipAt, Nat.add_assoc, Nat.add_comm] using congrArg (b :: ·) ih

/-- Folding the innermost block changes a representative, independent of the matrix. -/
theorem innermost_fold_nonidentity (prior : List Bool) (n₁ n₂ : Bool) :
    normalize (prior ++ [n₁, n₂])
        (foldAt prior.length (prior ++ [n₁, n₂]) (flipAt (prior ++ [n₁, n₂]) (prior.length + 1))) ≠
      flipAt (prior ++ [n₁, n₂]) (prior.length + 1) := by
  rw [innermost_representative]
  induction prior with
  | nil => cases n₁ <;> cases n₂ <;> decide
  | cons b rest ih =>
    cases b <;> simpa [foldAt, PEqualNP.ResolutionCover.OrderedQuantifierAccumulator.normalize] using ih

end IdentityGapCompression
