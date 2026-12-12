import OrderedGrayGuards

namespace PEqualNP.ResolutionCover.OrderedGuardedReplay

open OrderedBinaryReplay (State a b)
open OrderedGrayGuards (Slots slot slot_nondecreasing slot_fixes_top)
open OrderedSmallGenerators (run run_append)
open OrderedReplayProbe (IsCut label_of_probe_paths accepts_through_segment backwardCut_valid)

def play (steps : Slots) (q : State) : State := run (steps.map slot) q

@[simp] theorem play_append (left right : Slots) (q : State) :
    play (left ++ right) q = play right (play left q) := by
  simpa only [play, List.map_append] using run_append (left.map slot) (right.map slot) q

theorem play_fixes_top (steps : Slots) : play steps 3 = 3 := by
  induction steps with
  | nil => rfl
  | cons first rest ih =>
    change play rest (slot first 3) = 3
    rwa [slot_fixes_top]

private theorem play_order (steps : Slots) {x y : State} (h : x ≤ y) :
    play steps x ≤ play steps y := by
  induction steps generalizing x y with
  | nil => exact h
  | cons first rest ih => exact ih (slot_nondecreasing first x y h)

structure Row where
  marked : Bool
  up : Slots
  down : Slots

def idealGuard (marked up : Bool) : Slots := if marked then [some up] else []

def idealRow (row : Row) : Row :=
  ⟨row.marked, idealGuard row.marked true, idealGuard row.marked false⟩

def Sound (row : Row) : Prop :=
  (∀ q, play row.up q ≤ play (idealRow row).up q) ∧
    (∀ q, play row.down q ≤ play (idealRow row).down q)

def Exact (row : Row) : Prop :=
  (∀ q, play row.up q = play (idealRow row).up q) ∧
    (∀ q, play row.down q = play (idealRow row).down q)

def frontRow (row : Row) : Slots := row.up ++ ([some false, some true] ++ row.down)

def backRow (row : Row) : Slots := row.up ++ [some false]

def front (rows : List Row) : Slots := rows.flatMap frontRow

def back (rows : List Row) : Slots := rows.flatMap backRow

def finish : Slots := [some true, some true, some false, some false]

def block (rows : List Row) : Slots := front rows ++ (back rows ++ finish)

def blocks (input : List (List Row)) : Slots := input.flatMap block

def hasEmpty (rows : List Row) : Bool := rows.any fun row => !row.marked

def memory (bit : Bool) : State := if bit then 1 else 0

private theorem play_frontRow (row : Row) (q : State) :
    play (frontRow row) q = play row.down (b (a (play row.up q))) := by
  simp only [frontRow, play_append]
  rfl

private theorem play_backRow (row : Row) (q : State) :
    play (backRow row) q = a (play row.up q) := by
  rw [backRow, play_append]
  rfl

private theorem exact_frontRow (row : Row) (exactly : Exact row) (bit : Bool) :
    play (frontRow row) (memory bit) = memory (bit || !row.marked) := by
  rw [play_frontRow, exactly.1, exactly.2]
  cases marked : row.marked <;> cases bit <;> simp [idealRow, idealGuard, marked] <;> decide

private theorem exact_backRow (row : Row) (exactly : Exact row) (bit : Bool) :
    play (backRow row) (memory bit) = memory (bit && row.marked) := by
  rw [play_backRow, exactly.1]
  cases marked : row.marked <;> cases bit <;> simp [idealRow, idealGuard, marked] <;> decide

theorem exact_front (rows : List Row) (exactly : ∀ row ∈ rows, Exact row) (bit : Bool) :
    play (front rows) (memory bit) = memory (bit || hasEmpty rows) := by
  induction rows generalizing bit with
  | nil => simp [front, play, run, hasEmpty]
  | cons row tail ih =>
    change play (frontRow row ++ front tail) (memory bit) = _
    rw [play_append, exact_frontRow row (exactly row (by simp)),
      ih (fun r hr => exactly r (List.mem_cons_of_mem _ hr))]
    simp [hasEmpty, Bool.or_assoc]

theorem exact_back (rows : List Row) (exactly : ∀ row ∈ rows, Exact row) (bit : Bool) :
    play (back rows) (memory bit) = memory (bit && !hasEmpty rows) := by
  induction rows generalizing bit with
  | nil => simp [back, play, run, hasEmpty]
  | cons row tail ih =>
    change play (backRow row ++ back tail) (memory bit) = _
    rw [play_append, exact_backRow row (exactly row (by simp)),
      ih (fun r hr => exactly r (List.mem_cons_of_mem _ hr))]
    cases mark : row.marked <;> cases bit <;> simp [hasEmpty, mark]

theorem exact_block_zero (rows : List Row) (exactly : ∀ row ∈ rows, Exact row) :
    play (block rows) 0 = 0 := by
  change play (block rows) (memory false) = 0
  rw [block, play_append, play_append, exact_front rows exactly, exact_back rows exactly]
  cases hasEmpty rows <;> decide

private theorem frontRow_dom (row : Row) (sound : Sound row) {x y : State} (h : x ≤ y) :
    play (frontRow row) x ≤ play (frontRow (idealRow row)) y := by
  rw [play_frontRow, play_frontRow]
  have up : play row.up x ≤ play (idealRow row).up y :=
    Nat.le_trans (sound.1 x) (play_order (idealRow row).up h)
  have tagged := slot_nondecreasing (some true) _ _
    (slot_nondecreasing (some false) _ _ up)
  exact Nat.le_trans (sound.2 _) (play_order (idealRow row).down tagged)

private theorem backRow_dom (row : Row) (sound : Sound row) {x y : State} (h : x ≤ y) :
    play (backRow row) x ≤ play (backRow (idealRow row)) y := by
  rw [play_backRow, play_backRow]
  exact slot_nondecreasing (some false) _ _
    (Nat.le_trans (sound.1 x) (play_order (idealRow row).up h))

private theorem fold_dom (word : Row → Slots) (rows : List Row)
    (point : ∀ row ∈ rows, ∀ x y, x ≤ y → play (word row) x ≤ play (word (idealRow row)) y)
    {x y : State} (ordered : x ≤ y) :
    play (rows.flatMap word) x ≤ play ((rows.map idealRow).flatMap word) y := by
  induction rows generalizing x y with
  | nil => exact ordered
  | cons row tail ih =>
    simp only [List.map_cons, List.flatMap_cons, play_append]
    exact ih (fun r hr => point r (List.mem_cons_of_mem _ hr)) (point row (by simp) x y ordered)

private theorem ideal_ideal (row : Row) : Exact (idealRow row) := by
  constructor <;> intro q <;> rfl

/-- Pointwise weakening of either guard preserves the block's safety. -/
theorem sound_block_zero (rows : List Row) (sound : ∀ row ∈ rows, Sound row) :
    play (block rows) 0 = 0 := by
  have exactIdeal (row : Row) (inRows : row ∈ rows.map idealRow) : Exact row := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp inRows
    exact ideal_ideal r
  have frontLe : play (front rows) 0 ≤ play (front (rows.map idealRow)) 0 :=
    fold_dom frontRow rows (fun r hr _ _ h => frontRow_dom r (sound r hr) h) (Nat.le_refl _)
  have backLe : play (back rows) (play (front rows) 0) ≤
      play (back (rows.map idealRow)) (play (front (rows.map idealRow)) 0) :=
    fold_dom backRow rows (fun r hr _ _ h => backRow_dom r (sound r hr) h) frontLe
  have bound : play (block rows) 0 ≤ play (block (rows.map idealRow)) 0 := by
    simp only [block, play_append]
    exact play_order finish backLe
  rw [exact_block_zero _ exactIdeal] at bound
  exact Fin.ext (Nat.le_antisymm bound (Nat.zero_le _))

theorem sound_blocks_zero (input : List (List Row))
    (sound : ∀ rows ∈ input, ∀ row ∈ rows, Sound row) : play (blocks input) 0 = 0 := by
  induction input with
  | nil => rfl
  | cons rows rest ih =>
    change play (block rows ++ blocks rest) 0 = 0
    rw [play_append, sound_block_zero rows (sound rows (by simp))]
    exact ih (fun rs hrs => sound rs (List.mem_cons_of_mem _ hrs))

/-- All sound blocks are safe, including those where some guards are weakened. -/
theorem sound_blocks_has_cut (input : List (List Row))
    (sound : ∀ rows ∈ input, ∀ row ∈ rows, Sound row) :
    ∃ c, IsCut ((blocks input).map slot) c :=
  ⟨_, backwardCut_valid (sound_blocks_zero input sound)⟩

private theorem finish_middle : play finish 1 = 3 := by decide

/-- The probe in an exact block reports an empty row whenever the preceding
word leaves the start at zero. The suffix may include weakened blocks. -/
theorem exact_probe (lead suffix : Slots) (rows : List Row)
    (prior : play lead 0 = 0) (exactly : ∀ row ∈ rows, Exact row)
    {cut : Nat → State → Bool}
    (valid : IsCut (((lead ++ front rows) ++ (back rows ++ (finish ++ suffix))).map slot) cut) :
    cut (lead.length + (front rows).length) 1 = hasEmpty rows := by
  have protocol : IsCut
      ((lead ++ front rows).map slot ++ (back rows ++ (finish ++ suffix)).map slot) cut := by
    simpa only [List.map_append] using valid
  have positive : hasEmpty rows = true → play (lead ++ front rows) 0 = 1 := by
    intro present
    rw [play_append, prior]
    change play (front rows) (memory false) = 1
    rw [exact_front rows exactly, present]
    rfl
  have negative : hasEmpty rows = false → play (back rows ++ (finish ++ suffix)) 1 = 3 := by
    intro absent
    change play (back rows ++ (finish ++ suffix)) (memory true) = 3
    rw [play_append, exact_back rows exactly, absent]
    change play (finish ++ suffix) 1 = 3
    rw [play_append, finish_middle, play_fixes_top]
  simpa only [List.length_map, List.length_append] using
    label_of_probe_paths protocol 1 (hasEmpty rows) positive negative

theorem before_finish_rejected (lead suffix : Slots) {cut : Nat → State → Bool}
    (valid : IsCut ((lead ++ (finish ++ suffix)).map slot) cut) :
    cut lead.length 1 = false := by
  have protocol : IsCut (lead.map slot ++ (finish ++ suffix).map slot) cut := by
    simpa only [List.map_append] using valid
  have forbiddenPath : play (finish ++ suffix) 1 = 3 := by
    rw [play_append, finish_middle, play_fixes_top]
  simpa only [List.length_map] using
    label_of_probe_paths protocol 1 false (fun impossible => by cases impossible)
      (fun _ => forbiddenPath)

/-- A drop at state one across an exact backward row certifies that it is empty. -/
theorem drop_implies_empty (lead suffix : Slots) (row : Row) (exactly : Exact row)
    {cut : Nat → State → Bool}
    (valid : IsCut ((lead ++ (backRow row ++ suffix)).map slot) cut)
    (accepted : cut lead.length 1 = true)
    (rejected : cut (lead.length + (backRow row).length) 1 = false) :
    row.marked = false := by
  cases mark : row.marked with
  | false => rfl
  | true =>
    have stable : play (backRow row) 1 = 1 := by
      change play (backRow row) (memory true) = 1
      rw [exact_backRow row exactly, mark]
      rfl
    have protocol : IsCut (lead.map slot ++ ((backRow row).map slot ++ suffix.map slot)) cut := by
      simpa only [List.map_append] using valid
    have follows := accepts_through_segment protocol (by simpa only [List.length_map] using accepted)
    change cut ((lead.map slot).length + ((backRow row).map slot).length)
        (play (backRow row) 1) = true at follows
    rw [List.length_map, List.length_map, stable, rejected] at follows
    cases follows

end PEqualNP.ResolutionCover.OrderedGuardedReplay
