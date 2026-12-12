import Mathlib

namespace ThreeStateWitnessCut

abbrev State := Fin 3
abbrev Letter := State → State

def run (word : List Letter) (q : State) : State :=
  word.foldl (fun x f => f x) q

theorem run_append (u v : List Letter) (q : State) :
    run (u ++ v) q = run v (run u q) := List.foldl_append

def checks (f : Letter) (failures : List Bool) : List Letter :=
  failures.map fun failed => if failed then f else id

theorem checks_fixed (f : Letter) (failures : List Bool) (x : State) (fixes : f x = x) :
    run (checks f failures) x = x := by
  induction failures with
  | nil => rfl
  | cons flag rest ih =>
    cases flag <;> simpa [checks, run, fixes] using ih

theorem checks_once (f : Letter) (failures : List Bool) (x y : State)
    (moves : f x = y) (fixes : f y = y) :
    run (checks f failures) x = if failures.any id then y else x := by
  induction failures with
  | nil => rfl
  | cons flag rest ih =>
    cases flag
    · simpa [checks, run] using ih
    · simpa [checks, run, moves] using checks_fixed f rest y fixes

def lowerInit : Letter := ![0, 1, 1]
def upperInit : Letter := ![1, 1, 2]
def lower : Letter := ![0, 0, 2]
def upper : Letter := ![0, 2, 2]

def writeLower (flags : List Bool) : List Letter :=
  [lowerInit] ++ checks upper flags ++ [lower]

def writeUpper (flags : List Bool) : List Letter :=
  [upperInit] ++ checks lower flags ++ [upper]

theorem lower_fixed (flags : List Bool) : run (writeLower flags) 0 = 0 := by
  have h := checks_fixed upper flags 0 (by decide)
  simp only [writeLower, run_append]
  change lower (run (checks upper flags) (lowerInit 0)) = 0
  change lower (run (checks upper flags) 0) = 0
  rw [h]
  decide

theorem upper_fixed (flags : List Bool) : run (writeUpper flags) 2 = 2 := by
  have h := checks_fixed lower flags 2 (by decide)
  simp only [writeUpper, run_append]
  change upper (run (checks lower flags) (upperInit 2)) = 2
  change upper (run (checks lower flags) 2) = 2
  rw [h]
  decide

theorem lower_effect (flags : List Bool) :
    run (writeLower flags) 2 = if flags.any id then 2 else 0 := by
  have h := checks_once upper flags 1 2 (by decide) (by decide)
  simp only [writeLower, run_append]
  change lower (run (checks upper flags) 1) = _
  rw [h]
  cases flags.any id <;> decide

theorem upper_effect (flags : List Bool) :
    run (writeUpper flags) 0 = if flags.any id then 0 else 2 := by
  have h := checks_once lower flags 1 0 (by decide) (by decide)
  simp only [writeUpper, run_append]
  change upper (run (checks lower flags) 1) = _
  rw [h]
  cases flags.any id <;> decide

end ThreeStateWitnessCut
