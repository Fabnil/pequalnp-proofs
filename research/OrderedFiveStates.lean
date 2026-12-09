import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.ResolutionCover.OrderedFiveStates

abbrev State := Fin 5

inductive Letter where
  | down
  | up
  | idle

open Letter

def lower : State → State := ![0, 0, 1, 2, 4]
def raise : State → State := ![1, 3, 3, 4, 4]

def step : Letter → State → State
  | down => lower
  | up => raise
  | idle => id

theorem transitions_nondecreasing (letter : Letter) :
    ∀ x y : State, x ≤ y → step letter x ≤ step letter y := by
  cases letter <;> decide

abbrev Word := List Letter

def run (word : Word) (initial : State) : State :=
  word.foldl (fun state action => step action state) initial

theorem run_append (left right : Word) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp only [run, List.foldl_append]

theorem run_fixes_top (word : Word) : run word 4 = 4 := by
  induction word with
  | nil => rfl
  | cons action tail ih =>
    change run tail (step action 4) = 4
    cases action <;> exact ih

private theorem run_idles (length : Nat) (q : State) :
    run (List.replicate length idle) q = q := by
  induction length with
  | zero => rfl
  | succ length ih => exact ih

def guarded (actions : Word) (marks : List Bool) : Word :=
  marks.flatMap fun marked => if marked then actions else List.replicate actions.length idle

private theorem guard_steady (actions : Word) (marks : List Bool) {first steady : State}
    (enters : run actions first = steady) (fixed : run actions steady = steady) :
    run (guarded actions marks) first = if marks.any id then steady else first := by
  induction marks generalizing first with
  | nil => rfl
  | cons marked rest ih =>
    cases marked with
    | false =>
      change run (List.replicate actions.length idle ++ guarded actions rest) first =
        if rest.any id then steady else first
      rw [run_append, run_idles, ih enters]
    | true =>
      change run (actions ++ guarded actions rest) first = steady
      rw [run_append, enters, ih fixed]
      simp

theorem guard_tables (q : State) :
    run [up, down] q = (![0, 2, 2, 4, 4] : State → State) q ∧
    run [down, up, down] q = (![0, 0, 2, 2, 4] : State → State) q ∧
    run [up, down, down] q = (![0, 1, 1, 4, 4] : State → State) q := by
  exact (by decide : ∀ q : State,
    run [up, down] q = (![0, 2, 2, 4, 4] : State → State) q ∧
    run [down, up, down] q = (![0, 0, 2, 2, 4] : State → State) q ∧
    run [up, down, down] q = (![0, 1, 1, 4, 4] : State → State) q) q

private theorem run_guard_ba (marks : List Bool) (q : State) :
    run (guarded [up, down] marks) q = if marks.any id then run [up, down] q else q :=
  guard_steady _ _ rfl ((by decide : ∀ q : State,
    run [up, down] (run [up, down] q) = run [up, down] q) q)

private theorem run_guard_aba (marks : List Bool) (q : State) :
    run (guarded [down, up, down] marks) q =
      if marks.any id then run [down, up, down] q else q :=
  guard_steady _ _ rfl ((by decide : ∀ q : State,
    run [down, up, down] (run [down, up, down] q) = run [down, up, down] q) q)

private theorem run_guard_baa (marks : List Bool) (q : State) :
    run (guarded [up, down, down] marks) q =
      if marks.any id then run [up, down, down] q else q :=
  guard_steady _ _ rfl ((by decide : ∀ q : State,
    run [up, down, down] (run [up, down, down] q) = run [up, down, down] q) q)

/-- Each guarded subword is repeated independently, once for each marked
column. The separate scans matter because their products need not commute. -/
def writeOne (marks : List Bool) : Word :=
  guarded [up, down] marks ++ [down, up] ++
    guarded [down, up, down] marks ++ guarded [up, down, down] marks

def writeZero (marks : List Bool) : Word := guarded [up, down] marks ++ [down]

def reject (marks : List Bool) : Word :=
  [up] ++ guarded [down, up, down] marks ++ [up, down, down] ++
    guarded [up, down] marks ++ [down]

def finish : Word := [up, up, down, down, down]

def memory (label : Bool) : State := if label then 1 else 0

theorem writer_effect (marks : List Bool) (label : Bool) :
    run (writeOne marks) (memory label) = memory (label || !(marks.any id)) := by
  simp only [writeOne, run_append, run_guard_ba, run_guard_aba, run_guard_baa]
  cases marks.any id <;> cases label <;> decide

theorem eraser_effect (marks : List Bool) (label : Bool) :
    run (writeZero marks) (memory label) = memory (label && marks.any id) := by
  simp only [writeZero, run_append, run_guard_ba]
  cases marks.any id <;> cases label <;> decide

theorem reject_effect (marks : List Bool) (label : Bool) :
    run (reject marks) (memory label) =
      if label then if marks.any id then 1 else 4 else 0 := by
  simp only [reject, run_append, run_guard_ba, run_guard_aba]
  cases marks.any id <;> cases label <;> decide

theorem finish_effect : run finish 0 = 0 ∧ run finish 1 = 4 := by decide

abbrev Row := Bool × List Bool

def lastLabel : List Row → Option Bool
  | [] => none
  | row :: tail =>
    (lastLabel tail).orElse fun _ => if row.2.any id then none else some row.1

def frontRow (row : Row) : Word :=
  if row.1 then writeOne row.2 else writeZero row.2

def backRow (row : Row) : Word :=
  if row.1 then writeZero row.2 else reject row.2

def front : List Row → Word
  | [] => []
  | row :: tail => frontRow row ++ front tail

def back : List Row → Word
  | [] => []
  | row :: tail => back tail ++ backRow row

private theorem frontRow_effect (row : Row) (label : Bool) :
    run (frontRow row) (memory label) =
      memory (if row.2.any id then label else row.1) := by
  obtain ⟨keep, marks⟩ := row
  cases keep
  · change run (writeZero marks) (memory label) = memory (if marks.any id then label else false)
    rw [eraser_effect]
    cases marks.any id <;> cases label <;> rfl
  · change run (writeOne marks) (memory label) = memory (if marks.any id then label else true)
    rw [writer_effect]
    cases marks.any id <;> cases label <;> rfl

theorem forward_probe (rows : List Row) (label : Bool) :
    run (front rows) (memory label) = memory ((lastLabel rows).getD label) := by
  induction rows generalizing label with
  | nil => rfl
  | cons row tail ih =>
    rw [front, run_append, frontRow_effect, ih, lastLabel]
    cases lastLabel tail <;> cases row.2.any id <;> rfl

private def settled : Option Bool → State
  | none => 1
  | some true => 0
  | some false => 4

private theorem backRow_zero (row : Row) : run (backRow row) 0 = 0 := by
  obtain ⟨keep, marks⟩ := row
  cases keep
  · exact reject_effect marks false
  · exact eraser_effect marks false

private theorem back_zero (rows : List Row) : run (back rows) 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons row tail ih => rw [back, run_append, ih, backRow_zero]

private theorem backRow_one (row : Row) :
    run (backRow row) 1 = if row.2.any id then 1 else settled (some row.1) := by
  obtain ⟨keep, marks⟩ := row
  cases keep
  · change run (reject marks) (memory true) = _
    rw [reject_effect]
    cases marks.any id <;> rfl
  · change run (writeZero marks) (memory true) = _
    rw [eraser_effect]
    cases marks.any id <;> rfl

private theorem back_settled (rows : List Row) :
    run (back rows) 1 = settled (lastLabel rows) := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [back, run_append, ih, lastLabel]
    cases lastLabel tail with
    | none =>
      change run (backRow row) 1 =
        settled (if row.2.any id then none else some row.1)
      rw [backRow_one]
      cases row.2.any id <;> rfl
    | some label =>
      cases label
      · exact run_fixes_top _
      · exact backRow_zero _

def block (rows : List Row) : Word := front rows ++ (back rows ++ finish)

theorem block_zero (rows : List Row) : run (block rows) 0 = 0 := by
  change run (block rows) (memory false) = 0
  rw [block, run_append, forward_probe, run_append]
  cases result : lastLabel rows with
  | none =>
    change run finish (run (back rows) 0) = 0
    rw [back_zero, finish_effect.1]
  | some label =>
    cases label
    · change run finish (run (back rows) 0) = 0
      rw [back_zero, finish_effect.1]
    · change run finish (run (back rows) 1) = 0
      rw [back_settled, result]
      exact finish_effect.1

def blocks (input : List (List Row)) : Word := input.flatMap block

theorem blocks_zero (input : List (List Row)) : run (blocks input) 0 = 0 := by
  induction input with
  | nil => rfl
  | cons rows tail ih =>
    change run (block rows ++ blocks tail) 0 = 0
    rw [run_append, block_zero, ih]
def Follows (steps : Word) (offset : Nat) (cut : Nat → State → Bool) : Prop :=
  ∀ (i : Nat) (within : i < steps.length) (q : State),
    cut (offset + i) q = true → cut (offset + i + 1) (step (steps[i]'within) q) = true

def IsCut (steps : Word) (cut : Nat → State → Bool) : Prop :=
  cut 0 0 = true ∧ cut steps.length 4 = false ∧ Follows steps 0 cut

private theorem follows_left {left right : Word} {offset : Nat}
    {cut : Nat → State → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows left offset cut := by
  intro i within q yes
  have bound : i < (left ++ right).length := by simp only [List.length_append]; omega
  simpa only [List.getElem_append_left within] using whole i bound q yes

private theorem follows_right {left right : Word} {offset : Nat}
    {cut : Nat → State → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows right (offset + left.length) cut := by
  intro i within q yes
  have bound : left.length + i < (left ++ right).length := by
    simpa only [List.length_append, Nat.add_lt_add_iff_left] using within
  have atIndex : (left ++ right)[left.length + i]'bound = right[i]'within := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have next := whole (left.length + i) bound q (by simpa only [Nat.add_assoc] using yes)
  simpa only [Nat.add_assoc, atIndex] using next

private theorem run_accepts (steps : Word) (offset : Nat) (cut : Nat → State → Bool)
    (follows : Follows steps offset cut) (q : State) (yes : cut offset q = true) :
    cut (offset + steps.length) (run steps q) = true := by
  induction steps generalizing offset q with
  | nil => simpa [run] using yes
  | cons update tail ih =>
    have next : cut (offset + 1) (step update q) = true := by
      have nextEdge := follows 0 (by simp) q (by simpa only [Nat.add_zero] using yes)
      change cut (offset + 0 + 1) (step update q) = true at nextEdge
      simpa only [Nat.add_zero] using nextEdge
    have followsTail : Follows tail (offset + 1) cut := by
      exact follows_right (left := [update]) (right := tail) follows
    simpa [run, Nat.add_assoc, Nat.add_comm 1 tail.length] using
      ih (offset + 1) followsTail (step update q) next

/-- A prefix path forces acceptance, and a suffix path to the forbidden state forces rejection. -/
theorem label_of_probe_paths {left right : Word} {cut : Nat → State → Bool}
    (valid : IsCut (left ++ right) cut) (q : State) (bit : Bool)
    (positive : bit = true → run left 0 = q)
    (negative : bit = false → run right q = 4) : cut left.length q = bit := by
  rcases valid with ⟨starts, rejects, follows⟩
  cases bit with
  | true =>
    have reaches := positive rfl
    have accepted := run_accepts left 0 cut (follows_left follows) 0 starts
    simpa only [Nat.zero_add, reaches] using accepted
  | false =>
    have reaches := negative rfl
    cases label : cut left.length q with
    | false => rfl
    | true =>
      have accepted := run_accepts right left.length cut
        (by simpa only [Nat.zero_add] using follows_right follows) q label
      rw [reaches, ← List.length_append, rejects] at accepted
      cases accepted

def backwardCut (steps : Word) (t : Nat) (q : State) : Bool :=
  decide (run (steps.drop t) q ≠ 4)

theorem backwardCut_valid {steps : Word} (safe : run steps 0 = 0) :
    IsCut steps (backwardCut steps) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [backwardCut, safe]
  · simp [backwardCut, run]
  · intro t within q atState
    simp only [backwardCut, Nat.zero_add] at atState ⊢
    rw [List.drop_eq_getElem_cons within] at atState
    exact atState

def leftSteps (before : List (List Row)) (rows : List Row) : Word :=
  blocks before ++ front rows

def rightSteps (rows : List Row) (after : List (List Row)) : Word :=
  (back rows ++ finish) ++ blocks after

def schedule (before after : List (List Row)) (rows : List Row) : Word :=
  leftSteps before rows ++ rightSteps rows after

theorem probe_paths (before after : List (List Row)) (rows : List Row) :
    run (leftSteps before rows) 0 = memory ((lastLabel rows).getD false) ∧
    run (rightSteps rows after) 1 = if (lastLabel rows).getD false then 0 else 4 := by
  constructor
  · rw [leftSteps, run_append, blocks_zero]
    exact forward_probe rows false
  · rw [rightSteps, run_append, run_append, back_settled]
    cases lastLabel rows with
    | none =>
      change run (blocks after) (run finish 1) = 4
      rw [finish_effect.2, run_fixes_top]
    | some label =>
      cases label with
      | false =>
        change run (blocks after) (run finish 4) = 4
        rw [run_fixes_top, run_fixes_top]
      | true =>
        change run (blocks after) (run finish 0) = 0
        rw [finish_effect.1, blocks_zero]

theorem schedule_zero (before after : List (List Row)) (rows : List Row) :
    run (schedule before after rows) 0 = 0 := by
  have join : schedule before after rows = blocks before ++ (block rows ++ blocks after) := by
    simp [schedule, leftSteps, rightSteps, block, List.append_assoc]
  rw [join, run_append, run_append, blocks_zero, block_zero, blocks_zero]

/-- For arbitrary surrounding blocks, the probe in state one reports the last
row with no marks, or false if there is none. Every edge is one of the two
ordered maps or identity. The bottom and forbidden top finishes stay distinct. -/
theorem five_state_replay_safe_forced
    (before after : List (List Row)) (rows : List Row) :
    run (schedule before after rows) 0 = 0 ∧
    run (schedule before after rows) 4 = 4 ∧
    (∃ cut, IsCut (schedule before after rows) cut) ∧
    ∀ cut, IsCut (schedule before after rows) cut →
      cut (leftSteps before rows).length 1 = (lastLabel rows).getD false := by
  have safe := schedule_zero before after rows
  refine ⟨safe, run_fixes_top _, ⟨_, backwardCut_valid safe⟩, ?_⟩
  intro cut valid
  refine label_of_probe_paths (right := rightSteps rows after) valid 1
    ((lastLabel rows).getD false) ?_ ?_
  · intro yes
    rw [(probe_paths before after rows).1, yes]
    rfl
  · intro no
    rw [(probe_paths before after rows).2, no]
    rfl

end PEqualNP.ResolutionCover.OrderedFiveStates
