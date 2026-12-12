import Mathlib

namespace PEqualNP.Research.SynchronizedTailPromotion

theorem alternating_prefix_capacity {n m : ℕ} (label : Fin n → Fin m)
    (ordered : ∀ i j, i < j → 2 * (label i).val + 1 ≤ 2 * (label j).val) : n ≤ m := by
  have small : StrictMono label := by
    intro i j hij
    have h := ordered i j hij
    change (label i).val < (label j).val
    omega
  simpa using Fintype.card_le_of_injective label small.injective

private def parity3 (mask x : ℕ) : Bool :=
  ((mask.testBit 0 && x.testBit 0) ^^ (mask.testBit 1 && x.testBit 1)) ^^
    (mask.testBit 2 && x.testBit 2)

private def occupied (mask : ℕ) (offset : Bool) : List ℕ :=
  (List.range 8).filter fun x => parity3 mask x ^^ offset

private def cuts : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i < j)).flatMap fun j =>
      ((List.range 8).filter fun k => decide (j < k ∧ 0 < i)).map fun k => (i, j, k)

private def rankAt (cut : ℕ × ℕ × ℕ) (x : ℕ) : ℕ :=
  (decide (cut.1 ≤ x)).toNat + (decide (cut.2.1 ≤ x)).toNat +
    (decide (cut.2.2 ≤ x)).toNat

private def quadPair (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  f 0 ^^^ f i ^^^ f j ^^^ f (i + j)

private def quadKey (cut : ℕ × ℕ × ℕ) : ℕ :=
  let f := rankAt cut
  quadPair f 1 2 + 4 * quadPair f 1 4 + 16 * quadPair f 2 4

private def cubicZero (cut : ℕ × ℕ × ℕ) : Bool :=
  ((List.range 8).foldl (fun n x => n ^^^ rankAt cut x) 0) == 0

private def originalKey (carry : Bool) : ℕ := if carry then 32 else 1

private def keys (carry : Bool) : List ℕ :=
  ((List.range 8).drop 1).flatMap fun mask =>
    [false, true].flatMap fun offset =>
      let active := occupied mask offset
      (cuts.filter fun cut => cubicZero cut && ((active.map (rankAt cut)) == [0, 1, 2, 3])).map
        fun cut => 64 * mask + (quadKey cut ^^^ originalKey carry)

set_option maxHeartbeats 2000000 in
/-- No common quadratic high-row correction can promote the same next tail bit. -/
theorem high_row_key_separation : (keys false).any ((keys true).contains) = false := by
  decide

set_option maxHeartbeats 2000000 in
theorem high_row_key_separation_with_wrap :
    (keys false).any (fun key => (keys true).contains (key ^^^ 48)) = false := by
  decide

end PEqualNP.Research.SynchronizedTailPromotion

#print axioms PEqualNP.Research.SynchronizedTailPromotion.alternating_prefix_capacity
#print axioms PEqualNP.Research.SynchronizedTailPromotion.high_row_key_separation
#print axioms PEqualNP.Research.SynchronizedTailPromotion.high_row_key_separation_with_wrap
