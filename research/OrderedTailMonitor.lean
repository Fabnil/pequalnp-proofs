import Mathlib

namespace PEqualNP.Research.OrderedTailMonitor

/-- Pack the low ordinal after a good high bit. Reserve one endpoint. -/
def encode (keepHigh : Bool) (x : ℕ) : ℕ :=
  x + if keepHigh then 1 else 0

def sentinel (keepHigh : Bool) (size : ℕ) : ℕ :=
  if keepHigh then 0 else size

/-- The upper half has high bit true. Collapse the unwanted half to one endpoint. -/
def compress (keepHigh : Bool) (size code : ℕ) : ℕ :=
  if keepHigh then (if code < size then 0 else code - size + 1) else min code size

def step (keepHigh : Bool) (size : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if keepHigh then
    if x = 0 then 0 else compress true size (f (x - 1))
  else
    if size ≤ x then size else compress false size (f x)

theorem run_single (keepHigh : Bool) (size : ℕ) (f : ℕ → ℕ) (x : ℕ)
    (inside : x < size) (codeRange : f x < 2 * size) :
    step keepHigh size f (encode keepHigh x) =
      if (decide (size ≤ f x) : Bool) = keepHigh then
        encode keepHigh (f x % size)
      else sentinel keepHigh size := by
  have positive : 0 < size := by omega
  cases keepHigh <;> by_cases good : size ≤ f x
  · simp [step, encode, compress, good, sentinel]
  · have below : f x < size := by omega
    simp [step, encode, inside, compress, good, Nat.mod_eq_of_lt below, min_eq_left below.le]
  · have stretch : f x % size = f x - size := by
      rw [Nat.mod_eq_sub_mod good, Nat.mod_eq_of_lt (by omega)]
    simp [step, encode, compress, good, stretch]
  · simp [step, encode, compress, good, show f x < size by omega, sentinel]

theorem step_monotone (keepHigh : Bool) (size : ℕ) (f : ℕ → ℕ)
    (ordered : Monotone f) : Monotone (step keepHigh size f) := by
  intro x y hxy
  cases keepHigh
  · simp only [step, Bool.false_eq_true, ite_false, compress]
    by_cases hy : size ≤ y
    · split_ifs <;> omega
    · have hx : ¬ size ≤ x := by omega
      simpa only [ite_eq_right hx, ite_eq_right hy] using
        min_le_min_right size (ordered hxy)
  · simp only [step, ite_true, compress]
    by_cases hx : x = 0
    · simp [hx]
    · have hy : y ≠ 0 := by omega
      have sorted : f (x - 1) ≤ f (y - 1) := ordered (by omega)
      simp only [ite_eq_right hx, ite_eq_right hy]
      split_ifs <;> omega

theorem sentinel_fixed (keepHigh : Bool) (size : ℕ) (f : ℕ → ℕ) :
    step keepHigh size f (sentinel keepHigh size) = sentinel keepHigh size := by
  cases keepHigh <;> simp [step, sentinel]

def run (keepHigh : Bool) (size : ℕ) (word : List (ℕ → ℕ)) (x : ℕ) : ℕ :=
  word.foldl (fun y f => step keepHigh size f y) x

def runUntilMismatch (keepHigh : Bool) (size : ℕ) : List (ℕ → ℕ) → ℕ → Option ℕ
  | [], x => some x
  | f :: tail, x =>
    if (decide (size ≤ f x) : Bool) = keepHigh then
      runUntilMismatch keepHigh size tail (f x % size)
    else none

private theorem run_sentinel (keepHigh : Bool) (size : ℕ) (word : List (ℕ → ℕ)) :
    run keepHigh size word (sentinel keepHigh size) = sentinel keepHigh size := by
  induction word with
  | nil => rfl
  | cons f tail ih =>
    simpa only [run, List.foldl_cons, sentinel_fixed] using ih

theorem run_monitor (keepHigh : Bool) (size : ℕ) (word : List (ℕ → ℕ))
    (bounded : ∀ f ∈ word, ∀ x < size, f x < 2 * size) (x : ℕ) (inside : x < size) :
    run keepHigh size word (encode keepHigh x) =
      ((runUntilMismatch keepHigh size word x).map (encode keepHigh)).getD
        (sentinel keepHigh size) := by
  induction word generalizing x with
  | nil => rfl
  | cons f tail ih =>
    have range := bounded f (List.mem_cons_self ..) x inside
    change run keepHigh size tail (step keepHigh size f (encode keepHigh x)) = _
    rw [run_single keepHigh size f x inside range]
    simp only [runUntilMismatch]
    by_cases good : (decide (size ≤ f x) : Bool) = keepHigh
    · simp only [ite_eq_left good]
      exact ih (fun g hit => bounded g (List.mem_cons_of_mem f hit)) (f x % size)
        (Nat.mod_lt _ (by omega))
    · simp only [ite_eq_right good, Option.map_none, Option.getD_none]
      exact run_sentinel keepHigh size tail

end PEqualNP.Research.OrderedTailMonitor

#print axioms PEqualNP.Research.OrderedTailMonitor.step_monotone
#print axioms PEqualNP.Research.OrderedTailMonitor.sentinel_fixed
#print axioms PEqualNP.Research.OrderedTailMonitor.run_single
#print axioms PEqualNP.Research.OrderedTailMonitor.run_monitor
