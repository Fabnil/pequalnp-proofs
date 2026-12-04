import Mathlib.Data.Fin.Basic

namespace PEqualNP.ResolutionCover.OrderedBinaryReplay

abbrev State := Fin 4
abbrev Update := State → State

def a (q : State) : State := if q ≤ 1 then 0 else if q = 2 then 1 else 3
def b (q : State) : State := if q ≤ 1 then q + 1 else 3

theorem generators_nondecreasing :
    (∀ x y, x ≤ y → a x ≤ a y) ∧ (∀ x y, x ≤ y → b x ≤ b y) := by
  decide

def run (word : List Update) (q : State) : State :=
  word.foldl (fun state update => update state) q

private theorem run_append (left right : List Update) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp [run, List.foldl_append]

/-- The four words are read in chronological order. The first acts as
identity on the working states 0, 1 and 3. -/
def hold : List Update := [b, a, b, a]
def reset : List Update := [a, a, a, a]
def setOne : List Update := [a, b, b, a]
def rejectMiddle : List Update := [b, b, a, a]

theorem macro_tables :
    (∀ q, run hold q = if q = 2 then 3 else q) ∧
    (∀ q, run reset q = if q = 3 then 3 else 0) ∧
    (∀ q, run setOne q = if q ≤ 1 then 1 else 3) ∧
    (∀ q, run rejectMiddle q = if q = 0 then 0 else 3) := by
  decide

/-- A row stores its qualifying bit followed by its selected label. -/
abbrev Row := Bool × Bool

def frontRow (row : Row) : List Update :=
  if row.1 then if row.2 then setOne else reset else hold

def backRow (row : Row) : List Update :=
  if row.1 then if row.2 then reset else rejectMiddle else hold

def front : List Row → List Update
  | [] => []
  | row :: tail => frontRow row ++ front tail

def back : List Row → List Update
  | [] => []
  | row :: tail => back tail ++ backRow row

def lastLabel : List Row → Option Bool
  | [] => none
  | row :: tail => (lastLabel tail).orElse fun _ => if row.1 then some row.2 else none

private def memory (bit : Bool) : State := if bit then 1 else 0

private theorem frontRow_memory (row : Row) (before : Bool) :
    run (frontRow row) (memory before) = memory (if row.1 then row.2 else before) := by
  obtain ⟨test, label⟩ := row
  cases test <;> cases label <;> cases before <;> decide

private theorem front_memory (rows : List Row) (before : Bool) :
    run (front rows) (memory before) = memory ((lastLabel rows).getD before) := by
  induction rows generalizing before with
  | nil => rfl
  | cons row tail ih =>
    rw [front, run_append, frontRow_memory, ih, lastLabel]
    cases lastLabel tail <;> cases row.1 <;> rfl

private theorem front_top (rows : List Row) : run (front rows) 3 = 3 := by
  have step (row : Row) : run (frontRow row) 3 = 3 := by
    obtain ⟨test, label⟩ := row
    cases test <;> cases label <;> decide
  induction rows with
  | nil => rfl
  | cons row tail ih => rw [front, run_append, step, ih]

private def settled : Option Bool → State
  | none => 1
  | some true => 0
  | some false => 3

private theorem backRow_middle (row : Row) :
    run (backRow row) 1 = if row.1 then (if row.2 then 0 else 3) else 1 := by
  obtain ⟨test, label⟩ := row
  cases test <;> cases label <;> decide

private theorem backRow_endpoints (row : Row) :
    run (backRow row) 0 = 0 ∧ run (backRow row) 3 = 3 := by
  obtain ⟨test, label⟩ := row
  cases test <;> cases label <;> decide

private theorem back_endpoints (rows : List Row) :
    run (back rows) 0 = 0 ∧ run (back rows) 3 = 3 := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row tail ih =>
    rw [back, run_append, run_append, ih.1, ih.2]
    exact backRow_endpoints row

private theorem back_settles (rows : List Row) :
    run (back rows) 1 = settled (lastLabel rows) := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [back, run_append, ih, lastLabel]
    cases lastLabel tail with
    | none =>
      rw [settled, backRow_middle]
      cases row.1 <;> cases row.2 <;> rfl
    | some label =>
      cases label
      · exact (backRow_endpoints row).2
      · exact (backRow_endpoints row).1

def suffix (rows : List Row) : List Update := back rows ++ rejectMiddle
def block (rows : List Row) : List Update := front rows ++ suffix rows

theorem forward_probe (rows : List Row) :
    run (front rows) 0 = if (lastLabel rows).getD false then 1 else 0 :=
  front_memory rows false

theorem reverse_probe (rows : List Row) :
    run (suffix rows) 1 = if (lastLabel rows).getD false then 0 else 3 := by
  rw [suffix, run_append, back_settles]
  cases lastLabel rows with
  | none => decide
  | some label => cases label <;> decide

private theorem suffix_endpoints (rows : List Row) :
    run (suffix rows) 0 = 0 ∧ run (suffix rows) 3 = 3 := by
  rw [suffix, run_append, run_append, (back_endpoints rows).1, (back_endpoints rows).2]
  decide

theorem block_stable (rows : List Row) :
    run (block rows) 0 = 0 ∧ run (block rows) 3 = 3 := by
  constructor
  · rw [block, run_append, forward_probe]
    cases value : (lastLabel rows).getD false
    · exact (suffix_endpoints rows).1
    · simp [reverse_probe, value]
  · rw [block, run_append, front_top]
    exact (suffix_endpoints rows).2

private theorem front_row_letters (row : Row) (f : Update) (present : f ∈ frontRow row) :
    f = a ∨ f = b := by
  obtain ⟨test, label⟩ := row
  cases test <;> cases label <;>
    simp only [frontRow, Bool.false_eq_true, ite_false, ite_true, hold, reset, setOne,
      List.mem_cons, List.not_mem_nil, or_false] at present
  all_goals
    rcases present with h | h | h | h <;> first | exact Or.inl h | exact Or.inr h

private theorem back_row_letters (row : Row) (f : Update) (present : f ∈ backRow row) :
    f = a ∨ f = b := by
  obtain ⟨test, label⟩ := row
  cases test <;> cases label <;>
    simp only [backRow, Bool.false_eq_true, ite_false, ite_true, hold, reset, rejectMiddle,
      List.mem_cons, List.not_mem_nil, or_false] at present
  all_goals
    rcases present with h | h | h | h <;> first | exact Or.inl h | exact Or.inr h

private theorem front_letters (rows : List Row) (f : Update) (present : f ∈ front rows) :
    f = a ∨ f = b := by
  induction rows with
  | nil => simp [front] at present
  | cons row tail ih =>
    rw [front, List.mem_append] at present
    exact present.elim (front_row_letters row f) ih

private theorem back_letters (rows : List Row) (f : Update) (present : f ∈ back rows) :
    f = a ∨ f = b := by
  induction rows with
  | nil => simp [back] at present
  | cons row tail ih =>
    rw [back, List.mem_append] at present
    exact present.elim ih (back_row_letters row f)

theorem block_letters (rows : List Row) (f : Update) (present : f ∈ block rows) :
    f = a ∨ f = b := by
  rw [block, suffix, List.mem_append, List.mem_append] at present
  rcases present with frontHit | backHit | exitHit
  · exact front_letters rows f frontHit
  · exact back_letters rows f backHit
  · simp only [rejectMiddle, List.mem_cons, List.not_mem_nil, or_false] at exitHit
    rcases exitHit with h | h | h | h <;> first | exact Or.inl h | exact Or.inr h

def blocks : List (List Row) → List Update
  | [] => []
  | rows :: tail => block rows ++ blocks tail

theorem blocks_stable (inputs : List (List Row)) :
    run (blocks inputs) 0 = 0 ∧ run (blocks inputs) 3 = 3 := by
  induction inputs with
  | nil => exact ⟨rfl, rfl⟩
  | cons rows tail ih =>
    rw [blocks, run_append, run_append, (block_stable rows).1, (block_stable rows).2]
    exact ih

private theorem blocks_letters (inputs : List (List Row)) (f : Update)
    (present : f ∈ blocks inputs) : f = a ∨ f = b := by
  induction inputs with
  | nil => simp [blocks] at present
  | cons rows tail ih =>
    rw [blocks, List.mem_append] at present
    exact present.elim (block_letters rows f) ih

def schedule (before : List (List Row)) (rows : List Row) (after : List (List Row)) :
    List Update :=
  (blocks before ++ front rows) ++ (suffix rows ++ blocks after)

def probe (before : List (List Row)) (rows : List Row) : Nat :=
  (blocks before ++ front rows).length

theorem schedule_letters (before : List (List Row)) (rows : List Row)
    (after : List (List Row)) (f : Update) (present : f ∈ schedule before rows after) :
    f = a ∨ f = b := by
  have allBlocks : schedule before rows after = blocks before ++ block rows ++ blocks after := by
    simp [schedule, block, List.append_assoc]
  rw [allBlocks, List.mem_append, List.mem_append] at present
  rcases present with (early | center) | late
  · exact blocks_letters before f early
  · exact block_letters rows f center
  · exact blocks_letters after f late

theorem schedule_stable (before : List (List Row)) (rows : List Row)
    (after : List (List Row)) :
    run (schedule before rows after) 0 = 0 ∧ run (schedule before rows after) 3 = 3 := by
  have allBlocks : schedule before rows after = blocks before ++ block rows ++ blocks after := by
    simp [schedule, block, List.append_assoc]
  constructor <;>
    simp only [allBlocks, run_append, blocks_stable, block_stable]

def Coherent (word : List Update) (cut : Nat → State → Bool) : Prop :=
  cut 0 0 = true ∧ cut word.length 3 = false ∧
    ∀ (i : Nat) (inside : i < word.length) (q : State),
      cut i q = true → cut (i + 1) (word[i] q) = true

theorem exists_coherent (word : List Update) (safe : run word 0 ≠ 3) :
    ∃ cut, Coherent word cut := by
  refine ⟨fun t q => decide (run (word.drop t) q ≠ 3), ?_, ?_, ?_⟩
  · simpa using safe
  · simp [run]
  · intro t inside q accepted
    change decide (run (word.drop t) q ≠ 3) = true at accepted
    rw [List.drop_eq_getElem_cons inside] at accepted
    exact accepted

private theorem propagate (word : List Update) (cut : Nat → State → Bool)
    (edges : ∀ (i : Nat) (inside : i < word.length) (q : State),
      cut i q = true → cut (i + 1) (word[i] q) = true)
    (q : State) (accepts : cut 0 q = true) : cut word.length (run word q) = true := by
  induction word generalizing cut q with
  | nil => exact accepts
  | cons update tail ih =>
    have first : cut 1 (update q) = true :=
      edges 0 (by simp) q accepts
    have remaining : ∀ (i : Nat) (inside : i < tail.length) (s : State),
        cut (i + 1) s = true → cut (i + 1 + 1) (tail[i] s) = true := by
      intro i inside s accepted
      exact edges (i + 1) (by simpa using Nat.succ_lt_succ inside) s accepted
    exact ih (fun i s => cut (i + 1) s) remaining (update q) first

/-- Every coherent cut on any concatenation gives the bit of the last
qualifying row of the addressed block at state one. -/
theorem forced_readout (before : List (List Row)) (rows : List Row)
    (after : List (List Row)) (cut : Nat → State → Bool)
    (valid : Coherent (schedule before rows after) cut) :
    cut (probe before rows) 1 = (lastLabel rows).getD false := by
  let left := blocks before ++ front rows
  let right := suffix rows ++ blocks after
  have leftEdges : ∀ (i : Nat) (inside : i < left.length) (q : State),
      cut i q = true → cut (i + 1) (left[i] q) = true := by
    intro i inside q accepted
    have bound : i < (left ++ right).length := by
      simp only [List.length_append]
      omega
    have step := valid.2.2 i bound q accepted
    change cut (i + 1) ((left ++ right)[i] q) = true at step
    simpa only [List.getElem_append_left inside] using step
  have rightEdges : ∀ (i : Nat) (inside : i < right.length) (q : State),
      cut (left.length + i) q = true →
      cut (left.length + (i + 1)) (right[i] q) = true := by
    intro i inside q accepted
    have bound : left.length + i < (left ++ right).length := by
      simp only [List.length_append]
      omega
    have step := valid.2.2 (left.length + i) bound q accepted
    change cut (left.length + i + 1) ((left ++ right)[left.length + i] q) = true at step
    have letterEq : (left ++ right)[left.length + i]'bound = right[i] := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1
      exact Nat.add_sub_cancel_left _ _
    simpa only [letterEq, Nat.add_assoc] using step
  change cut left.length 1 = (lastLabel rows).getD false
  cases bit : (lastLabel rows).getD false
  · cases read : cut left.length 1
    · rfl
    · have forbidden := propagate right (fun i q => cut (left.length + i) q)
        rightEdges 1 (by simpa only [Nat.add_zero] using read)
      change cut (left.length + right.length) (run (suffix rows ++ blocks after) 1) = true
        at forbidden
      rw [run_append, reverse_probe, bit] at forbidden
      change cut (left.length + right.length) (run (blocks after) 3) = true at forbidden
      rw [(blocks_stable after).2] at forbidden
      have terminal : (schedule before rows after).length = left.length + right.length :=
        List.length_append
      rw [← terminal, valid.2.1] at forbidden
      cases forbidden
  · have starts := propagate left cut leftEdges 0 valid.1
    change cut left.length (run (blocks before ++ front rows) 0) = true at starts
    rw [run_append, (blocks_stable before).1, forward_probe, bit] at starts
    exact starts

end PEqualNP.ResolutionCover.OrderedBinaryReplay
