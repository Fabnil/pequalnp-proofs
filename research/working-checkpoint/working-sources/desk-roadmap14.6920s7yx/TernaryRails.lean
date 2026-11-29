import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.TernaryRails

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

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

/-- Pointwise inclusion of the sets of represented digits. -/
def RailsLE (a b : Rails) : Prop := ∀ z, a z = true → b z = true

theorem add_mono {a a' b b' : Rails} (ha : RailsLE a a') (hb : RailsLE b b') :
    RailsLE (evaluate addCircuit addOutputs a b) (evaluate addCircuit addOutputs a' b') := by
  intro z hz
  obtain ⟨x, y, hsum, hx, hy⟩ := (add_correct a b z).mp hz
  exact (add_correct a' b' z).mpr ⟨x, y, hsum, ha x hx, hb y hy⟩

/-- One copies the indicators. Two exchanges the indicators for one and two. -/
def scaleNonzero (c : Digit) (a : Rails) : Rails :=
  if c = 1 then a else fun z => a (2 * z)

theorem scaleNonzero_one (a : Rails) : scaleNonzero 1 a = a := rfl
theorem scaleNonzero_two (a : Rails) : scaleNonzero 2 a = fun z => a (2 * z) := rfl

theorem scaleNonzero_mono (c : Digit) {a a' : Rails} (ha : RailsLE a a') :
    RailsLE (scaleNonzero c a) (scaleNonzero c a') := by
  unfold scaleNonzero
  split
  · exact ha
  · exact fun z => ha (2 * z)

theorem scaleNonzero_oneHot :
    ∀ (c a : Digit), c ≠ 0 → scaleNonzero c (oneHot a) = oneHot (c * a) := by
  decide

private def nonzeroTerms {w : ℕ} (m : Fin w → Digit) : List (Fin w) :=
  (List.finRange w).filter fun j => decide (m j ≠ 0)

/-- One adder is used per nonzero coefficient, starting at the offset's indicators. -/
def affineRow {w : ℕ} (m : Fin w → Digit) (a : Fin w → Rails) (b : Rails) : Rails :=
  (nonzeroTerms m).foldl (fun acc j => evaluate addCircuit addOutputs acc (scaleNonzero (m j) (a j))) b

private theorem fold_oneHot {w : ℕ} (m a : Fin w → Digit)
    (terms : List (Fin w)) (nonzero : ∀ j ∈ terms, m j ≠ 0) (b : Digit) :
    terms.foldl
        (fun acc j => evaluate addCircuit addOutputs acc (scaleNonzero (m j) (oneHot (a j))))
        (oneHot b) =
      oneHot (b + (terms.map fun j => m j * a j).sum) := by
  induction terms generalizing b with
  | nil => simp
  | cons j rest ih =>
    have hj := nonzero j (by simp)
    have tail : ∀ i ∈ rest, m i ≠ 0 := fun i hi => nonzero i (by simp [hi])
    rw [List.foldl_cons, scaleNonzero_oneHot _ _ hj, add_oneHot, ih tail,
      List.map_cons, List.sum_cons, add_assoc]

theorem affineRow_oneHot {w : ℕ} (m a : Fin w → Digit) (b : Digit) :
    affineRow m (oneHot ∘ a) (oneHot b) = oneHot (b + ∑ j, m j * a j) := by
  have nonzero : ∀ j ∈ nonzeroTerms m, m j ≠ 0 := by
    intro j hj
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have unique : (nonzeroTerms m).Nodup :=
    (List.nodup_finRange w).filter _
  simp only [affineRow, Function.comp_apply]
  rw [fold_oneHot m a _ nonzero b, ← List.sum_toFinset (fun j => m j * a j) unique]
  apply congrArg (fun s : Digit => oneHot (b + s))
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have zero : m j = 0 := by
    by_contra hn
    exact hj (by simp [nonzeroTerms, hn])
  simp [zero]

theorem affineRow_mono {w : ℕ} (m : Fin w → Digit)
    {a a' : Fin w → Rails} {b b' : Rails}
    (ha : ∀ j, RailsLE (a j) (a' j)) (hb : RailsLE b b') :
    RailsLE (affineRow m a b) (affineRow m a' b') := by
  unfold affineRow
  generalize nonzeroTerms m = terms
  induction terms generalizing b b' with
  | nil => exact hb
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact ih (add_mono hb (scaleNonzero_mono (m j) (ha j)))

def affineRows {h w : ℕ} (m : Fin h → Fin w → Digit)
    (a : Fin w → Rails) (b : Fin h → Rails) : Fin h → Rails :=
  fun i => affineRow (m i) a (b i)

theorem affineRows_oneHot {h w : ℕ} (m : Fin h → Fin w → Digit)
    (a : Fin w → Digit) (b : Fin h → Digit) :
    affineRows m (oneHot ∘ a) (oneHot ∘ b) = fun i => oneHot (b i + ∑ j, m i j * a j) := by
  funext i
  exact affineRow_oneHot (m i) a (b i)

theorem affineRows_mono {h w : ℕ} (m : Fin h → Fin w → Digit)
    {a a' : Fin w → Rails} {b b' : Fin h → Rails}
    (ha : ∀ j, RailsLE (a j) (a' j)) (hb : ∀ i, RailsLE (b i) (b' i)) :
    ∀ i, RailsLE (affineRows m a b i) (affineRows m a' b' i) :=
  fun i => affineRow_mono (m i) ha (hb i)

/-- The number of adder invocations in the row folds. Scaling only selects input wires. -/
def affineAdderCalls {h w : ℕ} (m : Fin h → Fin w → Digit) : ℕ :=
  ∑ i, (nonzeroTerms (m i)).length

theorem affineAdderCalls_le {h w : ℕ} (m : Fin h → Fin w → Digit) :
    affineAdderCalls m ≤ h * w := by
  calc
    _ ≤ ∑ _i : Fin h, w := by
      apply Finset.sum_le_sum
      intro i _
      simpa [nonzeroTerms] using
        (List.length_filter_le (fun j => decide (m i j ≠ 0)) (List.finRange w))
    _ = _ := by simp

theorem affineSquareGateCost_le {w : ℕ} (m : Fin w → Fin w → Digit) :
    addCircuit.size * affineAdderCalls m ≤ 15 * w ^ 2 := by
  calc
    _ ≤ addCircuit.size * (w * w) := Nat.mul_le_mul_left _ (affineAdderCalls_le m)
    _ = _ := by rw [addCircuit_size, pow_two]

end PEqualNP.Outside.TernaryRails
