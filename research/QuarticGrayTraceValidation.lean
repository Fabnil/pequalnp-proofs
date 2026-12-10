import Mathlib

namespace PEqualNP.Research.QuarticGrayTraceValidation

def E : Bool → Fin 8 → Fin 8
  | false => ![0, 0, 0, 0, 0, 2, 5, 7]
  | true => ![1, 3, 4, 6, 7, 7, 7, 7]

def G : Bool → Fin 8 → Fin 8
  | false => ![0, 0, 0, 0, 0, 1, 6, 7]
  | true => ![0, 1, 6, 7, 7, 7, 7, 7]

def code : Fin 3 → Fin 8 := ![0, 1, 7]

def step : Bool → Fin 3 → Fin 3
  | false => ![0, 0, 2]
  | true => ![1, 2, 2]

theorem letters_ordered (b : Bool) : Monotone (E b) ∧ Monotone (G b) := by
  cases b <;> decide

theorem step_on_codes (a b : Bool) (q : Fin 3) :
    G b (E a (code q)) = code (step (a && b) q) := by
  cases a <;> cases b <;> fin_cases q <;> decide

theorem first_pair_image (y : Fin 8) :
    (∃ x : Fin 8, G true (E true x) = y) ↔ y = 1 ∨ y = 7 := by
  fin_cases y <;> decide

def parityCoeff (f : Bool → Fin 8 → Fin 8) (output : Fin 3) (mask : Fin 8) : Bool :=
  (List.finRange 8).foldl (fun acc x => acc ^^
    (if x.val &&& mask.val = x.val then
      (f false x).val.testBit output.val ^^ (f true x).val.testBit output.val
    else false)) false

def weight (mask : Fin 8) : Nat :=
  ((List.finRange 3).map (fun i => (mask.val.testBit i.val).toNat)).sum

/-- Each difference between the two parameter choices is affine in raw state. -/
theorem parameter_differences_affine : ∀ (output : Fin 3) (mask : Fin 8), 1 < weight mask →
    parityCoeff E output mask = false ∧ parityCoeff G output mask = false := by
  decide

def observation (previous failed : Bool) : Fin 3 :=
  if failed then 2 else if previous then 1 else 0

theorem step_observation (previous failed hit : Bool) :
    step hit (observation previous failed) = observation hit (failed || (previous && hit)) := by
  cases previous <;> cases failed <;> cases hit <;> decide

def monitor (hits : List Bool) (previous failed : Bool) : Fin 3 :=
  match hits with
  | [] => observation previous failed
  | hit :: rest => monitor rest hit (failed || (previous && hit))

theorem monitor_matches_scan (hits : List Bool) (previous failed : Bool) :
    hits.foldl (fun state hit => step hit state) (observation previous failed) =
      monitor hits previous failed := by
  induction hits generalizing previous failed with
  | nil => rfl
  | cons hit rest ih =>
    rw [List.foldl_cons, step_observation, monitor, ih]

#print axioms letters_ordered
#print axioms step_on_codes
#print axioms first_pair_image
#print axioms parameter_differences_affine
#print axioms monitor_matches_scan

end PEqualNP.Research.QuarticGrayTraceValidation
