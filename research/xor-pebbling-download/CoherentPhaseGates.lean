import Mathlib

namespace CoherentPhaseGates

def xorPhase (a b : Bool) : Bool := Bool.xor a b

def Implies (a b : Bool) : Prop := a = true → b = true

/-- A raw gate with one direction of cross-rail implication. -/
def RawGate (s t u v a b : Bool) : Prop :=
  Implies s a ∧ Implies b t ∧ Implies u b ∧ Implies (!a) v

/-- The rail coordinates are renamed so their joint idle assignment is all false. -/
def Projected (phase xIn xOut yIn yOut : Bool) : Prop :=
  ¬ (xIn = true ∧ yIn = true) ∧
    match phase with
    | false => Implies xIn xOut ∧ Implies xIn yOut
    | true => Implies yIn xOut ∧ Implies yIn yOut

theorem project_one_way :
    ∀ phase xIn xOut yIn yOut : Bool,
      (∃ a b : Bool, xorPhase a b = phase ∧ RawGate (!xOut) (!xIn) yIn yOut a b) ↔
        Projected phase xIn xOut yIn yOut := by
  unfold xorPhase RawGate Projected Implies
  intro phase
  cases phase <;> decide

/-- The two modes can entail a positive and a subsequent negative edge separately,
    despite joint feasibility of the two endpoint activations in both modes. -/
def Serial (s t y a b : Bool) : Prop :=
  Implies s a ∧ Implies t a ∧ Implies y b ∧ Implies b y

theorem serial_even :
    ∀ s t y : Bool,
      (∃ a b : Bool, xorPhase a b = false ∧ Serial s t y a b) ↔
        Implies s y ∧ Implies t y := by
  unfold xorPhase Serial Implies
  decide

theorem serial_odd :
    ∀ s t y : Bool,
      (∃ a b : Bool, xorPhase a b = true ∧ Serial s t y a b) ↔
        Implies y (!s) ∧ Implies y (!t) := by
  unfold xorPhase Serial Implies
  decide

/-- If a port-complete network uses exactly one true wire on each side,
    equality of a connecting wire indicator is affine in the orientation bits. -/
theorem wire_equation :
    ∀ src dst phase outPort inPort : Bool,
      ((Bool.xor src phase = outPort) ↔ (dst = inPort)) ↔
        Bool.xor dst src = Bool.xor (Bool.xor phase outPort) inPort := by
  decide

end CoherentPhaseGates

#print axioms CoherentPhaseGates.project_one_way
#print axioms CoherentPhaseGates.serial_even
#print axioms CoherentPhaseGates.serial_odd
#print axioms CoherentPhaseGates.wire_equation
