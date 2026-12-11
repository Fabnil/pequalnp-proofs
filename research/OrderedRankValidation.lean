import Mathlib

namespace OrderedRankValidation

abbrev State := Fin 4
abbrev Letter := State → State

def run (steps : List Letter) (q : State) : State :=
  steps.foldl (fun s step => step s) q

@[simp] theorem run_nil (q : State) : run [] q = q := rfl

@[simp] theorem run_cons (step : Letter) (steps : List Letter) (q : State) :
    run (step :: steps) q = run steps (step q) := rfl

@[simp] theorem run_append (a b : List Letter) (q : State) :
    run (a ++ b) q = run b (run a q) :=
  List.foldl_append

def write (flag : Bool) (q : State) : State :=
  if q = 0 ∨ q = 3 then q else if flag then 1 else 2

def reject (flag : Bool) (q : State) : State :=
  if flag = true ∧ q = 2 then 3 else q

def mark (flag : Bool) : Letter := if flag then write true else id

def preset (q : State) : State := if q = 0 then 0 else 2

def cap (q : State) : State := if q = 3 then 3 else 0

inductive Test where
  | allowance (allowed : Bool) (marked : List Bool)
  | clause (marked : List Bool)

def Test.passes : Test → Bool
  | .allowance allowed marked => allowed || !(marked.any id)
  | .clause marked => marked.any id

def Test.letters : Test → List Letter
  | .allowance allowed marked => write allowed :: marked.map reject
  | .clause marked => write false :: marked.map mark ++ [reject true]

private theorem reject_scan_1 (bits : List Bool) : run (bits.map reject) 1 = 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [reject] using ih

private theorem reject_scan_3 (bits : List Bool) : run (bits.map reject) 3 = 3 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [reject] using ih

private theorem reject_scan_2 (bits : List Bool) :
    run (bits.map reject) 2 = if bits.any id then 3 else 2 := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · simpa [reject] using ih
    · simpa [reject] using reject_scan_3 bits

private theorem mark_scan_1 (bits : List Bool) : run (bits.map mark) 1 = 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simpa [mark, write] using ih

private theorem mark_scan_2 (bits : List Bool) :
    run (bits.map mark) 2 = if bits.any id then 1 else 2 := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · simpa [mark] using ih
    · simpa [mark, write] using mark_scan_1 bits

private theorem reject_fixed (bits : List Bool) (q : State) (hq : q = 0 ∨ q = 3) :
    run (bits.map reject) q = q := by
  induction bits with
  | nil => rfl
  | cons b bits ih => rcases hq with rfl | rfl <;> simpa [reject] using ih

private theorem mark_fixed (bits : List Bool) (q : State) (hq : q = 0 ∨ q = 3) :
    run (bits.map mark) q = q := by
  induction bits with
  | nil => rfl
  | cons b bits ih => rcases hq with rfl | rfl <;> cases b <;> simpa [mark, write] using ih

theorem Test.fixed (test : Test) (q : State) (hq : q = 0 ∨ q = 3) :
    run test.letters q = q := by
  cases test with
  | allowance a bits =>
    simpa [Test.letters, write, hq] using reject_fixed bits q hq
  | clause bits =>
    have hstep : reject true q = q := by rcases hq with rfl | rfl <;> decide
    simp [Test.letters, write, hq, mark_fixed bits q hq, hstep]

theorem Test.live (test : Test) (q : State) (hq : q = 1 ∨ q = 2) :
    if test.passes then run test.letters q = 1 ∨ run test.letters q = 2
    else run test.letters q = 3 := by
  cases test with
  | allowance a bits =>
    rcases hq with rfl | rfl <;> cases a <;> cases h : bits.any id <;>
      simp [Test.letters, Test.passes, write, reject_scan_1, reject_scan_2, h]
  | clause bits =>
    rcases hq with rfl | rfl <;> cases h : bits.any id <;>
      simp [Test.letters, Test.passes, write, mark_scan_2, reject, h]

theorem scans_fixed (tests : List Test) (q : State) (hq : q = 0 ∨ q = 3) :
    run (tests.flatMap Test.letters) q = q := by
  induction tests with
  | nil => rfl
  | cons t tests ih => simpa [Test.fixed t q hq] using ih

def clock (tests : List Test) : List Letter :=
  preset :: tests.flatMap Test.letters ++ [cap]

private theorem scan_then_cap (tests : List Test) (q : State) (hq : q = 1 ∨ q = 2) :
    run (tests.flatMap Test.letters ++ [cap]) q =
      if tests.all Test.passes then 0 else 3 := by
  induction tests generalizing q with
  | nil => rcases hq with rfl | rfl <;> decide
  | cons t tests ih =>
    have ht := Test.live t q hq
    cases h : t.passes
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht
      simp [h, ht, scans_fixed tests 3 (Or.inr rfl), cap]
    · simp only [h, ↓reduceIte] at ht
      simpa [h] using ih (run t.letters q) ht

theorem clock_product (tests : List Test) (q : State) :
    run (clock tests) q = if (tests.all Test.passes || q == 0) then 0 else 3 := by
  by_cases h : q = 0
  · subst q
    simp [clock, preset, scans_fixed tests 0 (Or.inl rfl), cap]
  · simpa [clock, preset, h] using scan_then_cap tests 2 (Or.inr rfl)

theorem clock_rank (tests : List Test) :
    (Finset.univ.image (run (clock tests))).card =
      if tests.all Test.passes then 1 else 2 := by
  have eq : run (clock tests) =
      fun q => if (tests.all Test.passes || q == 0) then 0 else 3 :=
    funext (clock_product tests)
  rw [eq]
  cases tests.all Test.passes <;> decide

def legalLetter (f : Letter) : Prop :=
  Monotone f ∧ (∀ q, f (f q) = f q) ∧ f 0 = 0 ∧
    2 ≤ (Finset.univ.image f).card

theorem letters_legal :
    legalLetter preset ∧ legalLetter cap ∧
      (∀ b, legalLetter (write b)) ∧ (∀ b, legalLetter (reject b)) ∧
      (∀ b, legalLetter (mark b)) := by
  unfold legalLetter
  decide

namespace Locality

abbrev State₃ := Fin 3
abbrev Letter₃ := State₃ → State₃

def enter (q : State₃) : State₃ := if q = 0 then 0 else 1
def raise (q : State₃) : State₃ := if q = 0 then 0 else 2
def finish (q : State₃) : State₃ := if q = 2 then 2 else 0
def guarded (bad : Bool) : Letter₃ := if bad then raise else id

def replay (bits : List Bool) (q : State₃) : State₃ :=
  bits.foldl (fun s b => guarded b s) q

private theorem replay_zero (bits : List Bool) : replay bits 0 = 0 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> exact ih

private theorem replay_two (bits : List Bool) : replay bits 2 = 2 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> exact ih

private theorem replay_one (bits : List Bool) :
    replay bits 1 = if bits.any id then 2 else 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · exact ih
    · exact replay_two bits

theorem three_state_rank (bad : List Bool) :
    (Finset.univ.image fun q => finish (replay bad (enter q))).card =
      if bad.any id then 2 else 1 := by
  have eq : (fun q => finish (replay bad (enter q))) =
      fun q => if (q != 0 && bad.any id) then (2 : State₃) else 0 := by
    funext q
    fin_cases q <;> simp [enter, finish, replay_zero, replay_one]
  rw [eq]
  cases bad.any id <;> decide

end Locality

end OrderedRankValidation

theorem OrderedRankValidation.clock_rank_closed :
∀ (tests : List (Option Bool × List Bool)),
  let write := fun (b : Bool) (q : Fin 4) => if q = 0 ∨ q = 3 then q else if b then 1 else 2
  let kill := fun (b : Bool) (q : Fin 4) => if b = true ∧ q = 2 then 3 else q
  let word := fun (t : Option Bool × List Bool) => match t.1 with
    | none => write false :: t.2.map (fun b => if b then write true else id) ++ [kill true]
    | some b => write b :: t.2.map kill
  let passes := fun (t : Option Bool × List Bool) => match t.1 with
    | none => t.2.any id
    | some b => b || !(t.2.any id)
  let steps := (fun q : Fin 4 => if q = 0 then 0 else 2) ::
    tests.flatMap word ++ [fun q => if q = 3 then 3 else 0]
  (Finset.univ.image fun q => steps.foldl (fun r f => f r) q).card =
    if tests.all passes then 1 else 2 := by
  intro tests
  dsimp only
  let encode (t : Option Bool × List Bool) : OrderedRankValidation.Test :=
    match t.1 with
    | none => .clause t.2
    | some b => .allowance b t.2
  have words : (fun t => (encode t).letters) =
      fun t => match t.1 with
        | none => OrderedRankValidation.write false :: t.2.map OrderedRankValidation.mark ++
            [OrderedRankValidation.reject true]
        | some b => OrderedRankValidation.write b :: t.2.map OrderedRankValidation.reject := by
    funext t
    rcases t with ⟨mode, ys⟩
    cases mode <;> rfl
  have passes : OrderedRankValidation.Test.passes ∘ encode =
      fun t => match t.1 with
        | none => t.2.any id
        | some b => b || !(t.2.any id) := by
    funext t
    rcases t with ⟨mode, ys⟩
    cases mode <;> rfl
  have h := OrderedRankValidation.clock_rank (tests.map encode)
  simp only [OrderedRankValidation.clock, List.flatMap_map, List.all_map, words, passes] at h
  with_unfolding_all exact h
