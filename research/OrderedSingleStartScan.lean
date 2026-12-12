import Mathlib

namespace PEqualNP.Research.OrderedSingleStartScan

abbrev State := Fin 4
abbrev Update := State → State

def reset : Update := ![1, 1, 2, 3]
def kill : Update := ![0, 0, 2, 3]
def latch : Update := ![0, 2, 2, 3]
def finish : Update := ![0, 1, 3, 3]
def reflect : Update := ![2, 1, 0, 3]

def conjugate (f : Update) : Update := reflect ∘ f ∘ reflect

theorem reflection_involution : ∀ q, reflect (reflect q) = q := by decide

def letters : List Update := [reset, kill, latch, conjugate reset, conjugate kill,
  conjugate latch, finish]

theorem active_letters : ∀ i : Fin letters.length,
    Monotone letters[i.val] ∧ (Finset.univ.image letters[i.val]).card = 3 := by
  decide

def run (word : List Update) (q : State) : State :=
  word.foldl (fun state f => f state) q

@[simp] private theorem run_nil (q : State) : run [] q = q := rfl

@[simp] private theorem run_cons (f : Update) (w : List Update) (q : State) :
    run (f :: w) q = run w (f q) := rfl

@[simp] private theorem run_append (u v : List Update) (q : State) :
    run (u ++ v) q = run v (run u q) := by simp [run, List.foldl_append]

def tests (checks : List Bool) : List Update :=
  checks.map (fun check => if check then id else kill)

private theorem test_image (checks : List Bool) (q : State) :
    run (tests checks) q = if checks.all id then q else kill q := by
  have idempotent : ∀ q, kill (kill q) = kill q := by decide
  induction checks generalizing q with
  | nil => rfl
  | cons check rest ih =>
    simp only [tests, List.map_cons, run_cons, List.all_cons, id_eq]
    change run (tests rest) ((if check then id else kill) q) = _
    rw [ih]
    by_cases h : rest.all id = true <;> cases check <;> simp [h, idempotent]

def candidate (checks : List Bool) : List Update := reset :: tests checks ++ [latch]

private theorem candidate_table (checks : List Bool) :
    run (candidate checks) 0 = (if checks.all id then 2 else 0) ∧
    run (candidate checks) 2 = 2 ∧ run (candidate checks) 3 = 3 := by
  cases passes : checks.all id <;>
    simp only [candidate, run_cons, run_append, run_nil, test_image, passes] <;> decide

def scan (certificates : List (List Bool)) : List Update :=
  certificates.flatMap candidate

def succeeds (certificates : List (List Bool)) : Bool :=
  certificates.any (fun checks => checks.all id)

theorem scan_table (certificates : List (List Bool)) :
    run (scan certificates) 0 = (if succeeds certificates then 2 else 0) ∧
    run (scan certificates) 2 = 2 ∧ run (scan certificates) 3 = 3 := by
  induction certificates with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons checks tail ih =>
    obtain ⟨atZero, atTwo, atThree⟩ := candidate_table checks
    change run (candidate checks ++ scan tail) 0 = _ ∧
      run (candidate checks ++ scan tail) 2 = 2 ∧
      run (candidate checks ++ scan tail) 3 = 3
    simp only [run_append, atZero, atTwo, atThree, ih.2.1, ih.2.2, and_true]
    cases passes : checks.all id <;> simp [passes, succeeds, ih.1, ih.2.1]

private theorem reflected_scan (word : List Update) (q : State) :
    run (word.map conjugate) q = reflect (run word (reflect q)) := by
  induction word generalizing q with
  | nil =>
    exact (reflection_involution q).symm
  | cons f tail ih =>
    simp only [List.map_cons, run_cons, ih, conjugate, Function.comp_apply, reflection_involution]

def suffix (certificates : List (List Bool)) : List Update :=
  (scan certificates).map conjugate ++ [finish]

theorem suffix_table (certificates : List (List Bool)) :
    run (suffix certificates) 0 = 0 ∧
    run (suffix certificates) 2 = (if succeeds certificates then 0 else 3) ∧
    run (suffix certificates) 3 = 3 := by
  obtain ⟨atZero, atTwo, atThree⟩ := scan_table certificates
  have reflectZero : reflect 0 = 2 := by decide
  have reflectTwo : reflect 2 = 0 := by decide
  have reflectThree : reflect 3 = 3 := by decide
  simp only [suffix, run_append, reflected_scan, reflectZero, reflectTwo, reflectThree,
    atZero, atTwo, atThree]
  cases yes : succeeds certificates <;> decide

def block (certificates : List (List Bool)) : List Update :=
  scan certificates ++ suffix certificates

theorem block_boundaries (certificates : List (List Bool)) :
    run (block certificates) 0 = 0 ∧ run (block certificates) 3 = 3 := by
  obtain ⟨atZero, _, atThree⟩ := scan_table certificates
  obtain ⟨safeZero, probe, taboo⟩ := suffix_table certificates
  simp only [block, run_append, atZero, atThree, taboo, and_true]
  cases yes : succeeds certificates <;> simp [yes, safeZero, probe]

def blocks (inputs : List (List (List Bool))) : List Update := inputs.flatMap block

private theorem blocks_boundaries (inputs : List (List (List Bool))) :
    run (blocks inputs) 0 = 0 ∧ run (blocks inputs) 3 = 3 := by
  induction inputs with
  | nil => exact ⟨rfl, rfl⟩
  | cons certificates tail ih =>
    change run (block certificates ++ blocks tail) 0 = 0 ∧
      run (block certificates ++ blocks tail) 3 = 3
    simpa only [run_append, (block_boundaries certificates).1,
      (block_boundaries certificates).2] using ih

/-- At the probe the prefix from the sole start and the suffix to the sole
taboo give complementary certificates. The full trajectory is safe. -/
theorem shared_probe (before after : List (List (List Bool))) (certificates : List (List Bool)) :
    let left := blocks before ++ scan certificates
    let right := suffix certificates ++ blocks after
    run (left ++ right) 0 = 0 ∧
    (run left 0 = 2 ↔ succeeds certificates = true) ∧
    (run right 2 = 3 ↔ succeeds certificates = false) := by
  simp only [run_append, (blocks_boundaries before).1, (scan_table certificates).1,
    (suffix_table certificates).2.1]
  cases yes : succeeds certificates <;>
    simp [yes, blocks_boundaries, suffix_table]

end PEqualNP.Research.OrderedSingleStartScan

#print axioms PEqualNP.Research.OrderedSingleStartScan.active_letters
#print axioms PEqualNP.Research.OrderedSingleStartScan.shared_probe
