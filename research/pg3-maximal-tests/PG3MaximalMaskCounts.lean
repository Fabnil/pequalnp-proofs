import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

namespace PnpResearch.PG3MaskCounts

def encode (f : Fin 13 → Bool) : Nat := (BitVec.ofBoolListLE (List.ofFn f)).toNat

def lineMasks (i : Fin 13) : Nat :=
  ([523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357] : List Nat).getD i.val 0

def pointMasks (i : Fin 13) : Nat :=
  ([5137, 2083, 4166, 141, 282, 564, 1128, 2256, 4512, 833, 1666, 3332, 6664] : List Nat).getD i.val 0

theorem lineMasks_eq_encode : ∀ l : Fin 13, lineMasks l =
    encode (fun p => decide (p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9)) := by
  decide +kernel

theorem pointMasks_eq_encode : ∀ p : Fin 13, pointMasks p =
    encode (fun l => decide (p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9)) := by
  decide +kernel

def available (neighbors : Fin 13 → Nat) (selected : Nat) : Nat :=
  encode (fun i => (selected &&& neighbors i) == 0)

def closedMask (p : Nat) : Bool := available pointMasks (available lineMasks p) == p

def subsetMask (a b : Nat) : Bool := (a &&& b) == a

def degenerateMask (p : Nat) : Bool :=
  let l := available lineMasks p
  (List.finRange 13).any (fun i => subsetMask p (lineMasks i)) ||
    (List.finRange 13).any (fun i => subsetMask l (pointMasks i))

def closedMasks : List Nat := (List.range (2 ^ 13)).filter closedMask
def degenerateMasks : List Nat := closedMasks.filter degenerateMask
def genericMasks : List Nat := closedMasks.filter (fun p => !degenerateMask p)

private def block (i : Nat) : List Nat := List.range' (256 * i) 256

private theorem blocks_cover (k : Nat) : (List.range k).flatMap block = List.range (256 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.mul_succ]
    simp only [block, List.range_eq_range']
    simpa only [Nat.zero_add] using (List.range'_append_1 (s := 0) (m := 256 * k) (n := 256))

private theorem length_filter_blocks (f : Nat → Bool) :
    ((List.range (2 ^ 13)).filter f).length =
    ((List.range 32).map (fun i => ((block i).filter f).length)).sum := by
  have h : (List.range 32).flatMap block = List.range (2 ^ 13) := blocks_cover 32
  rw [← h, List.filter_flatMap, List.length_flatMap]

private def counts : List (Nat × Nat) :=
  [(117,48), (59,17), (55,17), (22,5), (59,17), (18,5), (22,5), (10,5),
    (59,17), (26,8), (22,5), (2,2), (18,5), (6,2), (10,5), (2,2),
    (59,17), (18,5), (22,5), (10,5), (26,8), (6,2), (2,2), (2,2),
    (18,5), (6,2), (10,5), (2,2), (6,2), (6,5), (2,2), (2,2)]

private def blockCounts (i : Nat) : Nat × Nat :=
  (((block i).filter closedMask).length,
    ((block i).filter (fun p => closedMask p && degenerateMask p)).length)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem blockCounts_ok (i : Nat) (hi : i < 32) :
    blockCounts i = counts.getD i (0, 0) := by
  interval_cases i <;> decide +kernel

theorem closedMasks_length : closedMasks.length = 704 := by
  rw [closedMasks, length_filter_blocks]
  have h : (List.range 32).map (fun i => ((block i).filter closedMask).length) =
      (List.range 32).map (fun i => (counts.getD i (0, 0)).1) :=
    List.map_congr_left (fun i hi => congrArg Prod.fst (blockCounts_ok i (List.mem_range.mp hi)))
  rw [h]
  decide +kernel

theorem degenerateMasks_length : degenerateMasks.length = 236 := by
  rw [degenerateMasks, closedMasks, List.filter_filter]
  have commute : (fun p => degenerateMask p && closedMask p) =
      (fun p => closedMask p && degenerateMask p) := funext fun p => Bool.and_comm _ _
  rw [commute, length_filter_blocks]
  have h : (List.range 32).map (fun i => ((block i).filter (fun p => closedMask p && degenerateMask p)).length) =
      (List.range 32).map (fun i => (counts.getD i (0, 0)).2) :=
    List.map_congr_left (fun i hi => congrArg Prod.snd (blockCounts_ok i (List.mem_range.mp hi)))
  rw [h]
  decide +kernel

private theorem complement_length (xs : List Nat) (p : Nat → Bool) (ht : xs.length = 704)
    (hd : (xs.filter p).length = 236) : (xs.filter (fun x => !p x)).length = 468 := by
  have h := List.length_eq_length_filter_add (l := xs) p
  rw [ht, hd] at h
  omega

theorem genericMasks_length : genericMasks.length = 468 := by
  unfold genericMasks
  apply complement_length closedMasks degenerateMask closedMasks_length
  rw [← degenerateMasks, degenerateMasks_length]

end PnpResearch.PG3MaskCounts
