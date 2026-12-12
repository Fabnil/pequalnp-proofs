import Mathlib

namespace PEqualNP.Research.DenseTwoPhaseCut

def phaseMap : Bool → Bool → Fin 4 → Fin 4
  | false, false => ![0, 2, 2, 3]
  | false, true => ![0, 1, 1, 3]
  | true, false => ![1, 2, 3, 3]
  | true, true => ![0, 0, 1, 2]

def block (label : Bool) (state : Fin 4) : Fin 4 :=
  phaseMap label true (phaseMap label false state)

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private def rawState (u v : Bool) : Fin 4 :=
  ⟨2 * u.toNat + v.toNat, by cases u <;> cases v <;> decide⟩

theorem decoder_bits : ∀ label phase high low : Bool,
    let H := bit label
    let ρ := bit phase
    let u := bit high
    let v := bit low
    let result := (phaseMap label phase (rawState high low)).val
    (u + v + u * v + ρ * (u + v)).val = result / 2 ∧
    (u * v + ρ * (u + v) + (1 + ρ + v) * H).val = result % 2 := by
  decide

theorem phase_monotone : ∀ label phase : Bool, Monotone (phaseMap label phase) := by
  decide

theorem forced_transition_rules :
    (∀ label : Bool, block label 0 = 0 ∧ block label 1 = 1) ∧
      phaseMap true false 0 = 1 ∧ phaseMap false true 1 = 1 := by
  decide

private theorem block_bounds :
    (∀ state : Fin 4, block true state ≤ 2) ∧
    (∀ label : Bool, ∀ state : Fin 4, state ≤ 2 → block label state ≤ 2) ∧
    (∀ state : Fin 4, state ≤ 2 → block false state ≤ 1) := by
  decide

def run (labels : List Bool) (state : Fin 4) : Fin 4 :=
  labels.foldl (fun state label => block label state) state

theorem run_fixes_endpoints (labels : List Bool) :
    run labels 0 = 0 ∧ run labels 1 = 1 := by
  induction labels with
  | nil => exact ⟨rfl, rfl⟩
  | cons label labels ih =>
    have h := forced_transition_rules.1 label
    simpa [run, h.1, h.2] using ih

private theorem run_preserves_low (labels : List Bool) (state : Fin 4) (hstate : state ≤ 2) :
    run labels state ≤ 2 := by
  induction labels generalizing state with
  | nil => exact hstate
  | cons label labels ih => exact ih _ (block_bounds.2.1 label state hstate)

/-- An earlier positive block and a final negative one reduce the whole image to {0,1}. -/
theorem run_two_values (before afterPositive : List Bool) (state : Fin 4) :
    run (before ++ [true] ++ afterPositive ++ [false]) state ≤ 1 := by
  have hpositive : block true (run before state) ≤ 2 := block_bounds.1 _
  have hsuffix := run_preserves_low afterPositive _ hpositive
  have hlast := block_bounds.2.2 _ hsuffix
  simpa [run, List.foldl_append] using hlast

#print axioms decoder_bits
#print axioms phase_monotone
#print axioms forced_transition_rules
#print axioms run_fixes_endpoints
#print axioms run_two_values

end PEqualNP.Research.DenseTwoPhaseCut
