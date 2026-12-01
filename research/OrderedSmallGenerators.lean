import Std

namespace PEqualNP.ResolutionCover.OrderedSmallGenerators

abbrev State := Fin 4
abbrev Map := State → State

def f (q : State) : State := if q ≤ 1 then 0 else q
def g (q : State) : State := if q = 2 then 1 else q
def h (q : State) : State := if q ≤ 1 then q + 1 else 3

theorem generators_order :
    (∀ a b, a ≤ b → f a ≤ f b) ∧
    (∀ a b, a ≤ b → g a ≤ g b) ∧
    (∀ a b, a ≤ b → h a ≤ h b) := by decide

def run (updates : List Map) (q : State) : State :=
  updates.foldl (fun s update => update s) q

theorem run_append (left right : List Map) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp [run, List.foldl_append]

def wordC : List Map := [f]
def wordK : List Map := [g]
def wordA : List Map := [f, g, h]
def wordD : List Map := [g, h, f]
def wordE₁ : List Map := [f, g]
def wordE₀ : List Map := [h, f, g]
def wordZ : List Map := [h, f, h, f]

theorem macros (q : State) :
    run wordC q = (if q ≤ 1 then 0 else q) ∧
    run wordK q = (if q = 2 then 1 else q) ∧
    run wordA q = (if q ≤ 1 then 1 else q) ∧
    run wordD q = (if q = 1 then 2 else q) ∧
    run wordE₁ q = (if q = 2 then 1 else if q = 1 then 0 else q) ∧
    run wordE₀ q = (if q = 2 then 3 else q) ∧
    run wordZ q = (if q = 0 then 0 else 3) := by
  exact (by decide : ∀ q : State,
    run wordC q = (if q ≤ 1 then 0 else q) ∧
    run wordK q = (if q = 2 then 1 else q) ∧
    run wordA q = (if q ≤ 1 then 1 else q) ∧
    run wordD q = (if q = 1 then 2 else q) ∧
    run wordE₁ q = (if q = 2 then 1 else if q = 1 then 0 else q) ∧
    run wordE₀ q = (if q = 2 then 3 else q) ∧
    run wordZ q = (if q = 0 then 0 else 3)) q

def enabled (word : List Map) (bad : List Bool) : List Map :=
  bad.flatMap fun present => if present then word else []

theorem run_enabled (word : List Map) (stable : ∀ q, run word (run word q) = run word q)
    (bad : List Bool) (q : State) :
    run (enabled word bad) q = if bad.any id then run word q else q := by
  induction bad generalizing q with
  | nil => rfl
  | cons test rest ih =>
    cases test with
    | false => simpa [enabled] using ih q
    | true =>
      change run (word ++ enabled word rest) q = run word q
      rw [run_append, ih, stable]
      simp

abbrev Row := Bool × List Bool

def frontRow (row : Row) : List Map :=
  if row.1 then wordA ++ enabled wordC row.2 ++ wordD
  else wordK ++ enabled wordD row.2 ++ wordC

def backRow (row : Row) : List Map :=
  if row.1 then enabled wordD row.2 ++ wordE₁
  else wordD ++ enabled wordK row.2 ++ wordE₀

def memory (b : Bool) : State := if b then 2 else 0

theorem frontRow_memory (row : Row) (before : Bool) :
    run (frontRow row) (memory before) =
      memory (if row.2.any id then before else row.1) := by
  obtain ⟨label, bad⟩ := row
  cases label <;> unfold frontRow <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals rw [run_append, run_append, run_enabled _ (by decide)]
  all_goals cases before <;> cases bad.any id <;> decide

theorem backRow_settle (row : Row) :
    run (backRow row) 1 = if row.2.any id then 1 else if row.1 then 0 else 3 := by
  obtain ⟨label, bad⟩ := row
  cases label <;> unfold backRow <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [run_append, run_append, run_enabled _ (by decide)]
    cases bad.any id <;> decide
  · rw [run_append, run_enabled _ (by decide)]
    cases bad.any id <;> decide

theorem backRow_endpoints (row : Row) :
    run (backRow row) 0 = 0 ∧ run (backRow row) 3 = 3 := by
  obtain ⟨label, bad⟩ := row
  cases label <;> unfold backRow <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · constructor <;> rw [run_append, run_append, run_enabled _ (by decide)]
    all_goals cases bad.any id <;> decide
  · constructor <;> rw [run_append, run_enabled _ (by decide)]
    all_goals cases bad.any id <;> decide

def lastQualifying : List Row → Option Bool
  | [] => none
  | row :: tail =>
    (lastQualifying tail).orElse fun _ => if row.2.any id then none else some row.1

def front : List Row → List Map
  | [] => []
  | row :: tail => frontRow row ++ front tail

def back : List Row → List Map
  | [] => []
  | row :: tail => back tail ++ backRow row

theorem front_memory (rows : List Row) (before : Bool) :
    run (front rows) (memory before) = memory ((lastQualifying rows).getD before) := by
  induction rows generalizing before with
  | nil => rfl
  | cons row rest ih =>
    rw [front, run_append, frontRow_memory, ih]
    rw [lastQualifying]
    cases lastQualifying rest <;> cases row.2.any id <;> rfl

def settled : Option Bool → State
  | none => 1
  | some false => 3
  | some true => 0

theorem back_endpoints (rows : List Row) :
    run (back rows) 0 = 0 ∧ run (back rows) 3 = 3 := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rest ih =>
    rw [back, run_append, run_append, ih.1, ih.2]
    exact backRow_endpoints row

theorem back_settles (rows : List Row) :
    run (back rows) 1 = settled (lastQualifying rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [back, run_append, ih]
    rw [lastQualifying]
    cases lastQualifying rest with
    | none =>
      rw [settled, backRow_settle]
      cases row.2.any id <;> cases row.1 <;> rfl
    | some b =>
      cases b
      · exact (backRow_endpoints row).2
      · exact (backRow_endpoints row).1

/-- The starting trajectory reaches state one at the probe exactly for the
label of the last row with no counterexample. -/
theorem front_forced_bit (rows : List Row) :
    run (front rows ++ wordK) 0 =
      if (lastQualifying rows).getD false then 1 else 0 := by
  rw [run_append]
  change run wordK (run (front rows) (memory false)) = _
  rw [front_memory]
  cases (lastQualifying rows).getD false <;> decide

/-- The suffix from the probed state leads to the forbidden endpoint exactly
when the selected label is false. -/
theorem back_forced_bit (rows : List Row) :
    run (back rows ++ wordZ) 1 =
      if (lastQualifying rows).getD false then 0 else 3 := by
  rw [run_append, back_settles]
  cases lastQualifying rows with
  | none => decide
  | some b => cases b <;> decide

theorem front_top (rows : List Row) : run (front rows) 3 = 3 := by
  have rowTop (row : Row) : run (frontRow row) 3 = 3 := by
    obtain ⟨label, bad⟩ := row
    cases label <;> unfold frontRow <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    all_goals rw [run_append, run_append, run_enabled _ (by decide)]
    all_goals cases bad.any id <;> decide
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [front, run_append, rowTop]
    exact ih

theorem whole_block_safe (rows : List Row) :
    run ((front rows ++ wordK) ++ (back rows ++ wordZ)) 0 = 0 ∧
    run ((front rows ++ wordK) ++ (back rows ++ wordZ)) 3 = 3 := by
  constructor
  · rw [run_append, front_forced_bit]
    by_cases test : (lastQualifying rows).getD false = true
    · simp [test, back_forced_bit]
    · have value : (lastQualifying rows).getD false = false := Bool.eq_false_iff.mpr test
      rw [value]
      change run (back rows ++ wordZ) 0 = 0
      rw [run_append, (back_endpoints rows).1]
      decide
  · rw [run_append, run_append (front rows) wordK, front_top]
    change run (back rows ++ wordZ) 3 = 3
    rw [run_append, (back_endpoints rows).2]
    decide

namespace Three

abbrev State := Fin 3
abbrev Map := State → State

def f (q : State) : State := if q = 2 then 2 else 0
def g (q : State) : State := if q = 0 then 1 else 2

theorem generators_order :
    (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ a b, a ≤ b → g a ≤ g b) := by decide

def run (updates : List Map) (q : State) : State :=
  updates.foldl (fun s update => update s) q

theorem run_append (left right : List Map) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp [run, List.foldl_append]

def frontRow (row : Row) : List Map :=
  if row.2.any id then [] else if row.1 then [f, g] else [f]

def backRow (row : Row) : List Map :=
  if row.2.any id then [] else if row.1 then [f] else [g, f]

def memory (b : Bool) : State := if b then 1 else 0

theorem frontRow_memory (row : Row) (before : Bool) :
    run (frontRow row) (memory before) =
      memory (if row.2.any id then before else row.1) := by
  unfold frontRow
  cases row.2.any id <;> cases row.1 <;> cases before <;> decide

theorem backRow_settle (row : Row) :
    run (backRow row) 1 = if row.2.any id then 1 else if row.1 then 0 else 2 := by
  unfold backRow
  cases row.2.any id <;> cases row.1 <;> decide

theorem backRow_endpoints (row : Row) :
    run (backRow row) 0 = 0 ∧ run (backRow row) 2 = 2 := by
  unfold backRow
  cases row.2.any id <;> cases row.1 <;> decide

def front : List Row → List Map
  | [] => []
  | row :: tail => frontRow row ++ front tail

def back : List Row → List Map
  | [] => []
  | row :: tail => back tail ++ backRow row

theorem front_memory (rows : List Row) (before : Bool) :
    run (front rows) (memory before) = memory ((lastQualifying rows).getD before) := by
  induction rows generalizing before with
  | nil => rfl
  | cons row rest ih =>
    rw [front, run_append, frontRow_memory, ih, lastQualifying]
    cases lastQualifying rest <;> cases row.2.any id <;> rfl

def settled : Option Bool → State
  | none => 1
  | some false => 2
  | some true => 0

theorem back_endpoints (rows : List Row) :
    run (back rows) 0 = 0 ∧ run (back rows) 2 = 2 := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rest ih =>
    rw [back, run_append, run_append, ih.1, ih.2]
    exact backRow_endpoints row

theorem back_settles (rows : List Row) :
    run (back rows) 1 = settled (lastQualifying rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [back, run_append, ih, lastQualifying]
    cases lastQualifying rest with
    | none =>
      rw [settled, backRow_settle]
      cases row.2.any id <;> cases row.1 <;> rfl
    | some b =>
      cases b
      · exact (backRow_endpoints row).2
      · exact (backRow_endpoints row).1

theorem front_forced_bit (rows : List Row) :
    run (front rows) 0 = if (lastQualifying rows).getD false then 1 else 0 :=
  front_memory rows false

theorem back_forced_bit (rows : List Row) :
    run (back rows ++ [g, f]) 1 =
      if (lastQualifying rows).getD false then 0 else 2 := by
  rw [run_append, back_settles]
  cases lastQualifying rows with
  | none => decide
  | some b => cases b <;> decide

theorem front_top (rows : List Row) : run (front rows) 2 = 2 := by
  have rowTop (row : Row) : run (frontRow row) 2 = 2 := by
    unfold frontRow
    cases row.2.any id <;> cases row.1 <;> decide
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [front, run_append, rowTop]
    exact ih

theorem whole_block_safe (rows : List Row) :
    run (front rows ++ (back rows ++ [g, f])) 0 = 0 ∧
    run (front rows ++ (back rows ++ [g, f])) 2 = 2 := by
  constructor
  · rw [run_append, front_forced_bit]
    by_cases test : (lastQualifying rows).getD false = true
    · simp [test, back_forced_bit]
    · have value : (lastQualifying rows).getD false = false := Bool.eq_false_iff.mpr test
      rw [value]
      change run (back rows ++ [g, f]) 0 = 0
      rw [run_append, (back_endpoints rows).1]
      decide
  · rw [run_append, front_top, run_append, (back_endpoints rows).2]
    decide

end Three

end PEqualNP.ResolutionCover.OrderedSmallGenerators
