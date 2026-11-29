import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.TernaryRails

open PEqualNP.CircuitLowerBounds

abbrev Digit := ZMod 3
abbrev Rails := Digit → Bool

private def andGate (a b : ℕ) : Gate := ⟨.and, [a, b]⟩
private def orGate (a b : ℕ) : Gate := ⟨.or, [a, b]⟩

/-- Input wires are the three indicators of each operand, first left then right. -/
def input (a b : Rails) : List Bool := [a 0, a 1, a 2, b 0, b 1, b 2]

-- Wires 6 through 14 are the nine pair indicators, in row-major order.
private def pairGates : List Gate :=
  [andGate 0 3, andGate 0 4, andGate 0 5,
   andGate 1 3, andGate 1 4, andGate 1 5,
   andGate 2 3, andGate 2 4, andGate 2 5]

def addOutputs (z : Digit) : ℕ := 16 + 2 * (show Fin 3 from z).val
def mulOutputs (z : Digit) : ℕ := 18 + (show Fin 3 from z).val

/-- Three output wires, respectively 16, 18, and 20. -/
def addCircuit : Circuit :=
  ⟨pairGates ++ [orGate 6 11, orGate 15 13,
                orGate 7 9, orGate 17 14,
                orGate 8 10, orGate 19 12], addOutputs 2⟩

/-- Three output wires, respectively 18, 19, and 20. -/
def mulCircuit : Circuit :=
  ⟨pairGates ++ [orGate 6 7, orGate 15 8, orGate 16 9, orGate 17 12,
                orGate 10 14, orGate 11 13], mulOutputs 2⟩

def evaluate (C : Circuit) (outputs : Digit → ℕ) (a b : Rails) : Rails :=
  fun z => (C.wires (input a b)).getD (outputs z) false

def convolution (op : Digit → Digit → Digit) (a b : Rails) (z : Digit) : Prop :=
  ∃ x y : Digit, op x y = z ∧ a x = true ∧ b y = true

theorem addCircuit_size : addCircuit.size = 15 := rfl
theorem mulCircuit_size : mulCircuit.size = 15 := rfl

theorem add_correct :
    ∀ (a b : Rails) (z : Digit),
      evaluate addCircuit addOutputs a b z = true ↔ convolution (· + ·) a b z := by
  unfold convolution
  decide

theorem mul_correct :
    ∀ (a b : Rails) (z : Digit),
      evaluate mulCircuit mulOutputs a b z = true ↔ convolution (· * ·) a b z := by
  unfold convolution
  decide

def oneHot (x : Digit) : Rails := fun z => decide (z = x)

private theorem convolution_oneHot (op : Digit → Digit → Digit) (x y z : Digit) :
    convolution op (oneHot x) (oneHot y) z ↔ oneHot (op x y) z = true := by
  simp only [convolution, oneHot, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact h.symm
  · intro h
    exact ⟨x, y, h.symm, rfl, rfl⟩

theorem add_oneHot (x y : Digit) :
    evaluate addCircuit addOutputs (oneHot x) (oneHot y) = oneHot (x + y) := by
  funext z
  rw [Bool.eq_iff_iff, add_correct]
  exact convolution_oneHot (· + ·) x y z

theorem mul_oneHot (x y : Digit) :
    evaluate mulCircuit mulOutputs (oneHot x) (oneHot y) = oneHot (x * y) := by
  funext z
  rw [Bool.eq_iff_iff, mul_correct]
  exact convolution_oneHot (· * ·) x y z

/-- Every gate is binary AND/OR and reads distinct earlier wires. -/
def StrictBinary (C : Circuit) : Prop :=
  ∀ j : Fin C.gates.length,
    let g := C.gates.get j
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 ∧ g.inputs.Nodup ∧
      ∀ a ∈ g.inputs, a < 6 + j.val

attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq

theorem addCircuit_strict : StrictBinary addCircuit := by
  unfold StrictBinary
  decide

theorem mulCircuit_strict : StrictBinary mulCircuit := by
  unfold StrictBinary
  decide

end PEqualNP.Outside.TernaryRails
