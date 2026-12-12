import Mathlib

namespace PEqualNP.Research.OrderedCarryScanner

def clock {A : Type*} [AddCommGroup A] (previous : A) :
    List A → List Bool → A
  | current :: labels, bit :: bits =>
    (if bit then previous + current else 0) + clock current labels bits
  | _, _ => 0

theorem carryChange {A : Type*} [AddCommGroup A] (doubleZero : ∀ a : A, a + a = 0)
    (previous label : A) (lower higher : List A) (suffix : List Bool) :
    clock previous (lower ++ label :: higher)
        (List.replicate lower.length false ++ true :: suffix) +
      clock previous (lower ++ label :: higher)
        (List.replicate lower.length true ++ false :: suffix) =
      previous + label := by
  induction lower generalizing previous with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append, clock,
      ite_true, Bool.false_eq_true, ite_false, zero_add]
    rw [add_assoc, doubleZero, add_zero]
  | cons current lower ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, clock,
      ite_true, Bool.false_eq_true, ite_false, zero_add]
    rw [add_comm (clock current (lower ++ label :: higher)
      (List.replicate lower.length false ++ true :: suffix)), add_assoc,
      add_comm (clock current (lower ++ label :: higher)
        (List.replicate lower.length true ++ false :: suffix)), ih]
    calc
      previous + current + (current + label) = (previous + label) + (current + current) := by
        abel
      _ = previous + label := by rw [doubleZero, add_zero]

abbrev State := Fin 4
abbrev Table := State → State

def start : Table := ![0, 1, 1, 1]
def finish : Table := ![0, 0, 0, 3]
def router : Table := ![2, 2, 2, 3]
def reflect : Table := ![3, 2, 1, 0]
def projectEnd : Table := ![0, 0, 3, 3]
def update (good : Bool) : Table :=
  if good then ![0, 2, 3, 3] else ![0, 1, 1, 3]
def reflected (f : Table) : Table := reflect ∘ f ∘ reflect
def rank (f : Table) : Nat := (Finset.univ.image f).card

theorem ordered_small_tables :
    ∀ f ∈ [start, finish, router, projectEnd, update false, update true,
      reflected start, reflected finish, reflected (update false), reflected (update true)],
      Monotone f ∧ rank f ≤ 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rank_three_update (good : Bool) : rank (update good) = 3 := by
  cases good <;> decide

def scan : List Bool → Table
  | [], x => x
  | good :: rest, x => scan rest (update good x)

def warning (previous : Bool) : List Bool → Bool
  | [] => false
  | good :: rest => (previous && good) || warning good rest

def buffer (previous : Bool) : State := if previous then 2 else 1

theorem scan_accepted (letters : List Bool) : scan letters 0 = 0 := by
  induction letters with
  | nil => rfl
  | cons good rest ih =>
    cases good <;> exact ih

theorem scan_failed (letters : List Bool) : scan letters 3 = 3 := by
  induction letters with
  | nil => rfl
  | cons good rest ih =>
    cases good <;> exact ih

theorem finish_scan (letters : List Bool) (previous : Bool) :
    finish (scan letters (buffer previous)) =
      if warning previous letters then 3 else 0 := by
  induction letters generalizing previous with
  | nil => cases previous <;> rfl
  | cons good rest ih =>
    cases previous <;> cases good
    · exact ih false
    · exact ih true
    · exact ih false
    · change finish (scan rest 3) = 3
      rw [scan_failed]
      rfl

def anySuccessful (candidates : List (List Bool)) : Bool :=
  candidates.any (fun letters => !warning false letters)

def search : List (List Bool) → Table
  | [], x => x
  | letters :: rest, x => search rest (finish (scan letters (start x)))

theorem search_accepted (candidates : List (List Bool)) : search candidates 0 = 0 := by
  induction candidates with
  | nil => rfl
  | cons letters rest ih =>
    change search rest (finish (scan letters 0)) = 0
    rw [scan_accepted]
    exact ih

theorem search_from_unaccepted (candidates : List (List Bool)) (x : State) (hx : x ≠ 0) :
    search candidates x =
      if anySuccessful candidates then 0 else if candidates.isEmpty then x else 3 := by
  induction candidates generalizing x with
  | nil => rfl
  | cons letters rest ih =>
    have hstart : start x = buffer false := by
      fin_cases x
      · exact (hx rfl).elim
      · rfl
      · rfl
      · rfl
    simp only [search, hstart, finish_scan, anySuccessful, List.any_cons, List.isEmpty_cons]
    by_cases h : warning false letters = true
    · simpa [h, anySuccessful] using ih 3 (by decide)
    · have hfalse := Bool.eq_false_iff.mpr h
      simpa [hfalse] using search_accepted rest

def suffix (candidates : List (List Bool)) (x : State) : State :=
  reflect (search candidates (reflect (router x)))

theorem safe_and_forced (candidates : List (List Bool)) (hne : candidates.isEmpty = false)
    (cut : State → Bool) (reach : cut (search candidates 1) = true)
    (safe : ∀ x, cut x = true → suffix candidates x ≠ 0) :
    suffix candidates (search candidates 1) = 3 ∧ cut 0 = anySuccessful candidates := by
  have h := search_from_unaccepted candidates 1 (by decide)
  have hp : suffix candidates 0 = if anySuccessful candidates then 3 else 0 := by
    change reflect (search candidates 1) = _
    rw [h, hne]
    cases anySuccessful candidates <;> rfl
  have hm : suffix candidates 3 = 3 := by
    change reflect (search candidates 0) = 3
    rw [search_accepted]
    rfl
  cases found : anySuccessful candidates
  · have hn : search candidates 1 = 3 := by simpa [found, hne] using h
    refine ⟨by rw [hn, hm], ?_⟩
    cases hcut : cut 0
    · rfl
    · exact (safe 0 hcut (by simpa [found] using hp)).elim
  · have hy : search candidates 1 = 0 := by simpa [found] using h
    exact ⟨by simp [hy, hp, found], by simpa [hy] using reach⟩

namespace SingleChannel

abbrev State := Fin 5
abbrev Table := State → State
abbrev Label := Bool × Bool
abbrev Candidate := List (List Label)

def startCandidate : Table := ![0, 1, 1, 1, 1]
def startClause : Table := ![0, 3, 3, 3, 4]
def finishClause : Table := ![0, 1, 4, 4, 4]
def finishCandidate : Table := ![0, 0, 0, 0, 4]
def router : Table := ![3, 3, 3, 3, 4]
def reflect : Table := ![4, 3, 2, 1, 0]
def projectEnd : Table := ![0, 0, 0, 4, 4]

def buffer (previous : Bool) : State := if previous then 2 else 3
def update (label : Label) : Table :=
  ![0, 1, if label.2 then 1 else buffer label.1, buffer label.1, 4]

def rank (f : Table) : Nat := (Finset.univ.image f).card

theorem ordered_small_tables :
    ∀ f ∈ [startCandidate, startClause, finishClause, finishCandidate, router, projectEnd],
      Monotone f ∧ rank f ≤ 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ordered_rank_four (label : Label) :
    Monotone (update label) ∧ rank (update label) = 4 := by
  rcases label with ⟨p, r⟩
  cases p <;> cases r <;> decide

def scan : List Label → Table
  | [], x => x
  | label :: rest, x => scan rest (update label x)

def hit (previous : Bool) : List Label → Bool
  | [] => false
  | label :: rest => (previous && label.2) || hit label.1 rest

theorem scan_fixed (letters : List Label) :
    scan letters 0 = 0 ∧ scan letters 1 = 1 ∧ scan letters 4 = 4 := by
  induction letters with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons label rest ih => exact ih

theorem finish_scan (letters : List Label) (previous : Bool) :
    finishClause (scan letters (buffer previous)) =
      if hit previous letters then 1 else 4 := by
  induction letters generalizing previous with
  | nil => cases previous <;> rfl
  | cons label rest ih =>
    rcases label with ⟨p, r⟩
    cases previous <;> cases r
    · exact ih p
    · exact ih p
    · exact ih p
    · change finishClause (scan rest 1) = 1
      rw [(scan_fixed rest).2.1]
      rfl

def allHits (clauses : Candidate) : Bool :=
  clauses.all (hit false)

def checkClauses : Candidate → Table
  | [], x => x
  | letters :: rest, x =>
      checkClauses rest (finishClause (scan letters (startClause x)))

theorem checkClauses_fixed (clauses : Candidate) :
    checkClauses clauses 0 = 0 ∧ checkClauses clauses 4 = 4 := by
  induction clauses with
  | nil => exact ⟨rfl, rfl⟩
  | cons letters rest ih =>
    constructor
    · change checkClauses rest (finishClause (scan letters 0)) = 0
      rw [(scan_fixed letters).1]
      exact ih.1
    · change checkClauses rest (finishClause (scan letters 4)) = 4
      rw [(scan_fixed letters).2.2]
      exact ih.2

theorem checkClauses_result (clauses : Candidate) :
    checkClauses clauses 1 = if allHits clauses then 1 else 4 := by
  induction clauses with
  | nil => rfl
  | cons letters rest ih =>
    change checkClauses rest (finishClause (scan letters (buffer false))) = _
    rw [finish_scan]
    by_cases h : hit false letters = true
    · simpa [allHits, h] using ih
    · have hfalse := Bool.eq_false_iff.mpr h
      simpa [allHits, hfalse] using (checkClauses_fixed rest).2

def anySuccessful (candidates : List Candidate) : Bool := candidates.any allHits

def search : List Candidate → Table
  | [], x => x
  | clauses :: rest, x =>
    search rest (finishCandidate (checkClauses clauses (startCandidate x)))

theorem search_accepted (candidates : List Candidate) : search candidates 0 = 0 := by
  induction candidates with
  | nil => rfl
  | cons clauses rest ih =>
    change search rest (finishCandidate (checkClauses clauses 0)) = 0
    rw [(checkClauses_fixed clauses).1]
    exact ih

theorem search_from_unaccepted (candidates : List Candidate) (x : State) (hx : x ≠ 0) :
    search candidates x =
      if anySuccessful candidates then 0 else if candidates.isEmpty then x else 4 := by
  induction candidates generalizing x with
  | nil => rfl
  | cons clauses rest ih =>
    have hstart : startCandidate x = 1 := by
      fin_cases x
      · exact (hx rfl).elim
      · rfl
      · rfl
      · rfl
      · rfl
    simp only [search, hstart, checkClauses_result, anySuccessful, List.any_cons, List.isEmpty_cons]
    by_cases h : allHits clauses = true
    · simpa [h, finishCandidate] using search_accepted rest
    · have hfalse := Bool.eq_false_iff.mpr h
      simpa [hfalse, anySuccessful, finishCandidate] using ih 4 (by decide)

def suffix (candidates : List Candidate) (x : State) : State :=
  reflect (search candidates (reflect (router x)))

theorem safe_and_forced (candidates : List Candidate) (hne : candidates.isEmpty = false)
    (cut : State → Bool) (reach : cut (search candidates 1) = true)
    (safe : ∀ x, cut x = true → suffix candidates x ≠ 0) :
    suffix candidates (search candidates 1) = 4 ∧ cut 0 = anySuccessful candidates := by
  have h := search_from_unaccepted candidates 1 (by decide)
  have hp : suffix candidates 0 = if anySuccessful candidates then 4 else 0 := by
    change reflect (search candidates 1) = _
    rw [h, hne]
    cases anySuccessful candidates <;> rfl
  have hm : suffix candidates 4 = 4 := by
    change reflect (search candidates 0) = 4
    rw [search_accepted]
    rfl
  cases found : anySuccessful candidates
  · have hn : search candidates 1 = 4 := by simpa [found, hne] using h
    refine ⟨by rw [hn, hm], ?_⟩
    cases hcut : cut 0
    · rfl
    · exact (safe 0 hcut (by simpa [found] using hp)).elim
  · have hy : search candidates 1 = 0 := by simpa [found, hne] using h
    exact ⟨by simp [hy, hp, found], by simpa [hy] using reach⟩

end SingleChannel

end PEqualNP.Research.OrderedCarryScanner

#print axioms PEqualNP.Research.OrderedCarryScanner.carryChange
#print axioms PEqualNP.Research.OrderedCarryScanner.ordered_small_tables
#print axioms PEqualNP.Research.OrderedCarryScanner.rank_three_update
#print axioms PEqualNP.Research.OrderedCarryScanner.finish_scan
#print axioms PEqualNP.Research.OrderedCarryScanner.safe_and_forced
#print axioms PEqualNP.Research.OrderedCarryScanner.SingleChannel.ordered_small_tables
#print axioms PEqualNP.Research.OrderedCarryScanner.SingleChannel.ordered_rank_four
#print axioms PEqualNP.Research.OrderedCarryScanner.SingleChannel.finish_scan
#print axioms PEqualNP.Research.OrderedCarryScanner.SingleChannel.checkClauses_result
#print axioms PEqualNP.Research.OrderedCarryScanner.SingleChannel.safe_and_forced
