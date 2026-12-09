import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.ResolutionCover.OrderedDenseThreshold

abbrev State := Fin 5

inductive Letter where
  | down
  | up

open Letter

def lower : State → State := ![0, 0, 0, 1, 3]
def raise : State → State := ![1, 2, 3, 4, 4]

def step : Letter → State → State
  | down => lower
  | up => raise

theorem letter_nondecreasing (letter : Letter) :
    ∀ x y : State, x ≤ y → step letter x ≤ step letter y := by
  cases letter <;> decide

theorem letter_nonidentity (letter : Letter) : ∃ q : State, step letter q ≠ q := by
  cases letter
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

abbrev Word := List Letter
abbrev Rows := List (List Bool)

def run (word : Word) (q : State) : State :=
  word.foldl (fun state letter => step letter state) q

theorem run_append (left right : Word) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp only [run, List.foldl_append]

def scan (unmarked marked : Word) (flags : List Bool) : Word :=
  flags.flatMap fun flag => if flag then marked else unmarked

private theorem scan_length (unmarked marked : Word) (width : Nat)
    (offLength : unmarked.length = width) (onLength : marked.length = width)
    (flags : List Bool) : (scan unmarked marked flags).length = width * flags.length := by
  induction flags with
  | nil => rfl
  | cons flag tail ih =>
    change ((if flag then marked else unmarked) ++ scan unmarked marked tail).length = _
    cases flag <;> simp [offLength, onLength, ih, Nat.mul_succ, Nat.add_comm]

private theorem scan_effect (unmarked marked : Word) (flags : List Bool)
    {initial steady : State}
    (offInitial : run unmarked initial = initial)
    (offSteady : run unmarked steady = steady)
    (onInitial : run marked initial = steady)
    (onSteady : run marked steady = steady) :
    run (scan unmarked marked flags) initial =
      if flags.any id then steady else initial := by
  induction flags generalizing initial with
  | nil => rfl
  | cons flag tail ih =>
    cases flag
    · change run (unmarked ++ scan unmarked marked tail) initial = _
      rw [run_append, offInitial, ih offInitial onInitial]
      rfl
    · change run (marked ++ scan unmarked marked tail) initial = steady
      rw [run_append, onInitial, ih offSteady onSteady]
      split <;> rfl

def encode (value : Bool) : State := if value then 1 else 0

def riseOpen : Word := [up, up, up, down]
def riseUnmarked : Word := [up, up, down, up, up, down]
def riseMarked : Word := [up, down, up, down, up, down]
def riseClose : Word := [up, up, up, down, down]

def fallOpen : Word := [up, up]
def fallUnmarked : Word := [down, up, up]
def fallMarked : Word := [up, down, up]
def fallClose : Word := [down, down]

def expose : Word := [up, up, up]
def hide : Word := [down, down]

/-- Constant-size computations of the two guarded letter tables on their
initial and stable states. Each comparison is about a physical word with no idles. -/
theorem scan_tables :
    run riseUnmarked 0 = 0 ∧ run riseUnmarked 1 = 1 ∧ run riseUnmarked 3 = 3 ∧
    run riseMarked 0 = 0 ∧ run riseMarked 1 = 0 ∧ run riseMarked 3 = 3 ∧
    run fallUnmarked 2 = 2 ∧ run fallUnmarked 3 = 3 ∧ run fallUnmarked 4 = 4 ∧
    run fallMarked 2 = 2 ∧ run fallMarked 3 = 4 ∧ run fallMarked 4 = 4 := by decide

def writeHigh (flags : List Bool) : Word :=
  riseOpen ++ scan riseUnmarked riseMarked flags ++ riseClose

def writeLow (flags : List Bool) : Word :=
  fallOpen ++ scan fallUnmarked fallMarked flags ++ fallClose

theorem writer_lengths (flags : List Bool) :
    (writeHigh flags).length = 9 + 6 * flags.length ∧
    (writeLow flags).length = 4 + 3 * flags.length := by
  simp only [writeHigh, writeLow, List.length_append,
    scan_length riseUnmarked riseMarked 6 rfl rfl,
    scan_length fallUnmarked fallMarked 3 rfl rfl]
  change 4 + (6 * flags.length + 5) = 9 + 6 * flags.length ∧
    2 + (3 * flags.length + 2) = 4 + 3 * flags.length
  constructor <;> omega

theorem writeHigh_effect (flags : List Bool) (value : Bool) :
    run (writeHigh flags) (encode value) = encode (value || !flags.any id) := by
  simp only [writeHigh, run_append]
  cases value
  · change run riseClose (run (scan riseUnmarked riseMarked flags) 1) = _
    rw [scan_effect riseUnmarked riseMarked flags (initial := 1) (steady := 0)
      (by decide) (by decide) (by decide) (by decide)]
    cases flags.any id <;> decide
  · change run riseClose (run (scan riseUnmarked riseMarked flags) 3) = _
    rw [scan_effect riseUnmarked riseMarked flags (initial := 3) (steady := 3)
      (by decide) (by decide) (by decide) (by decide)]
    cases flags.any id <;> decide

theorem writeLow_effect (flags : List Bool) (value : Bool) :
    run (writeLow flags) (encode value) = encode (value && flags.any id) := by
  simp only [writeLow, run_append]
  cases value
  · change run fallClose (run (scan fallUnmarked fallMarked flags) 2) = _
    rw [scan_effect fallUnmarked fallMarked flags (initial := 2) (steady := 2)
      (by decide) (by decide) (by decide) (by decide)]
    cases flags.any id <;> decide
  · change run fallClose (run (scan fallUnmarked fallMarked flags) 3) = _
    rw [scan_effect fallUnmarked fallMarked flags (initial := 3) (steady := 4)
      (by decide) (by decide) (by decide) (by decide)]
    cases flags.any id <;> decide

theorem bridge_effect : run expose 0 = 3 ∧ run expose 1 = 4 ∧
    run hide 3 = 0 ∧ run hide 4 = 1 := by decide

def someClear (rows : Rows) : Bool := rows.any fun flags => !flags.any id

def front (rows : Rows) : Word := rows.flatMap writeHigh ++ expose

def back (rows : Rows) : Word := hide ++ rows.flatMap writeLow

def blocks (groups : List Rows) : Word :=
  groups.flatMap fun rows => front rows ++ back rows

private theorem front_rows (rows : Rows) (value : Bool) :
    run (rows.flatMap writeHigh) (encode value) = encode (value || someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, run_append, writeHigh_effect, ih]
    simp only [someClear, List.any_cons, Bool.or_assoc]

private theorem back_rows (rows : Rows) (value : Bool) :
    run (rows.flatMap writeLow) (encode value) = encode (value && !someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, run_append, writeLow_effect, ih]
    simp only [someClear, List.any_cons]
    cases row.any id <;> cases rest.any (fun flags => !flags.any id) <;> cases value <;> rfl

private theorem front_effect (rows : Rows) (value : Bool) :
    run (front rows) (encode value) = run expose (encode (value || someClear rows)) := by
  rw [front, run_append, front_rows]

private theorem back_effect (rows : Rows) (value : Bool) :
    run (back rows) (run expose (encode value)) = encode (value && !someClear rows) := by
  rw [back, run_append]
  have paired : run hide (run expose (encode value)) = encode value := by cases value <;> decide
  rw [paired, back_rows]

theorem block_effect (rows : Rows) (value : Bool) :
    run (front rows ++ back rows) (encode value) = encode (value && !someClear rows) := by
  rw [run_append, front_effect, back_effect]
  cases value <;> cases someClear rows <;> rfl

theorem blocks_low (groups : List Rows) : run (blocks groups) 0 = 0 := by
  induction groups with
  | nil => rfl
  | cons rows rest ih =>
    change run ((front rows ++ back rows) ++ blocks rest) 0 = 0
    rw [run_append]
    exact (congrArg (run (blocks rest)) (block_effect rows false)).trans ih

theorem blocks_high_of_no_clear (groups : List Rows)
    (none : ∀ rows ∈ groups, someClear rows = false) : run (blocks groups) 1 = 1 := by
  induction groups with
  | nil => rfl
  | cons rows rest ih =>
    change run ((front rows ++ back rows) ++ blocks rest) 1 = 1
    rw [run_append]
    have stays := block_effect rows true
    rw [none rows List.mem_cons_self] at stays
    change run (front rows ++ back rows) 1 = 1 at stays
    rw [stays]
    exact ih fun other member => none other (List.mem_cons_of_mem _ member)

def leftSteps (earlier : List Rows) (rows : Rows) : Word := blocks earlier ++ front rows

def rightSteps (rows : Rows) (later : List Rows) : Word := back rows ++ (blocks later ++ expose)

def schedule (earlier : List Rows) (rows : Rows) (later : List Rows) : Word :=
  leftSteps earlier rows ++ rightSteps rows later

/-- The top-state query lies between the forward writes and the reverse
resets. A nonqualifying block must be followed only by nonqualifying blocks. -/
theorem packed_probe_paths (earlier : List Rows) (rows : Rows) (later : List Rows)
    (nonincreasing : someClear rows = false → ∀ other ∈ later, someClear other = false) :
    run (schedule earlier rows later) 0 = 3 ∧
      (someClear rows = true → run (leftSteps earlier rows) 0 = 4) ∧
      (someClear rows = false → run (rightSteps rows later) 4 = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [schedule, leftSteps, rightSteps, run_append, blocks_low]
    have returns := block_effect rows false
    change run (front rows ++ back rows) 0 = 0 at returns
    rw [run_append] at returns
    rw [returns, blocks_low]
    exact bridge_effect.1
  · intro yes
    rw [leftSteps, run_append, blocks_low]
    change run (front rows) (encode false) = 4
    rw [front_effect, yes]
    exact bridge_effect.2.1
  · intro no
    have stays := back_effect rows true
    change run (back rows) 4 = encode (true && !someClear rows) at stays
    rw [no] at stays
    rw [rightSteps, run_append, run_append, stays]
    change run expose (run (blocks later) 1) = 4
    rw [blocks_high_of_no_clear later (nonincreasing no)]
    exact bridge_effect.2.1

/-- Every transition in the schedule is one of the two tables, and both
tables occur, including when the selected block has no rows. -/
theorem packed_compulsory_letters (earlier : List Rows) (rows : Rows) (later : List Rows)
    (update : State → State) :
    update ∈ (schedule earlier rows later).map step ↔ update = lower ∨ update = raise := by
  constructor
  · intro present
    obtain ⟨letter, _, rfl⟩ := List.mem_map.mp present
    cases letter
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact List.mem_map.mpr ⟨down, by simp [schedule, rightSteps, back, hide], rfl⟩
    · exact List.mem_map.mpr ⟨up, by simp [schedule, leftSteps, front, expose], rfl⟩

def Follows (steps : Word) (offset : Nat) (cut : Nat → State → Bool) : Prop :=
  ∀ (i : Nat) (within : i < steps.length) (q : State),
    cut (offset + i) q = true → cut (offset + i + 1) (step steps[i] q) = true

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
  have bound : left.length + i < (left ++ right).length := by simpa using within
  have atIndex : (left ++ right)[left.length + i]'bound = right[i]'within := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have next := whole (left.length + i) bound q (by simpa only [Nat.add_assoc] using yes)
  simpa only [Nat.add_assoc, atIndex] using next

private theorem run_accepts (steps : Word) (offset : Nat) (cut : Nat → State → Bool)
    (follows : Follows steps offset cut) (q : State) (yes : cut offset q = true) :
    cut (offset + steps.length) (run steps q) = true := by
  induction steps generalizing offset q with
  | nil => simpa [run] using yes
  | cons letter tail ih =>
    have next : cut (offset + 1) (step letter q) = true := by
      have edge := follows 0 (by simp) q (by simpa only [Nat.add_zero] using yes)
      change cut (offset + 0 + 1) (step letter q) = true at edge
      simpa only [Nat.add_zero] using edge
    have rest : Follows tail (offset + 1) cut :=
      follows_right (left := [letter]) (right := tail) follows
    simpa [run, Nat.add_assoc, Nat.add_comm 1 tail.length] using
      ih (offset + 1) rest (step letter q) next

def backwardCut (steps : Word) (t : Nat) (q : State) : Bool :=
  decide (run (steps.drop t) q ≠ 4)

theorem backwardCut_valid {steps : Word} (safe : run steps 0 ≠ 4) :
    IsCut steps (backwardCut steps) := by
  refine ⟨by simp [backwardCut, safe], by simp [backwardCut, run], ?_⟩
  intro t within q accepted
  simp only [backwardCut, Nat.zero_add] at accepted ⊢
  rw [List.drop_eq_getElem_cons within] at accepted
  exact accepted

/-- The schedule admits a coherent cut, and every coherent cut gives the
threshold answer at the top-state probe. -/
theorem packed_safe_forced (earlier : List Rows) (rows : Rows) (later : List Rows)
    (nonincreasing : someClear rows = false → ∀ other ∈ later, someClear other = false) :
    (∃ cut, IsCut (schedule earlier rows later) cut) ∧
      ∀ cut, IsCut (schedule earlier rows later) cut →
        cut (leftSteps earlier rows).length 4 = someClear rows := by
  obtain ⟨safe, positive, negative⟩ := packed_probe_paths earlier rows later nonincreasing
  have different : run (schedule earlier rows later) 0 ≠ 4 := by rw [safe]; decide
  refine ⟨⟨_, backwardCut_valid different⟩, ?_⟩
  intro cut valid
  let left := leftSteps earlier rows
  let right := rightSteps rows later
  change IsCut (left ++ right) cut at valid
  change cut left.length 4 = someClear rows
  rcases valid with ⟨starts, rejects, follows⟩
  cases bit : someClear rows with
  | true =>
    have accepted := run_accepts left 0 cut (follows_left follows) 0 starts
    rw [positive bit] at accepted
    simpa only [Nat.zero_add] using accepted
  | false =>
    cases accepts : cut left.length 4 with
    | false => rfl
    | true =>
      have accepted := run_accepts right left.length cut
        (by simpa only [Nat.zero_add] using follows_right follows) 4 accepts
      rw [negative bit, ← List.length_append, rejects] at accepted
      cases accepted

end PEqualNP.ResolutionCover.OrderedDenseThreshold
