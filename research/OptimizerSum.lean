import ExplicitRealSum
import PolynomialCliqueTransfer

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound polynomial_eval_mono)
open scoped BigOperators

variable {U V : Type} {s : ℕ}

private def Gate.renameInputs {j : ℕ} (inputAt : U → V) : Gate U j → Gate V j
  | .input i => .input (inputAt i)
  | .affine bias terms => .affine bias terms
  | .clamp i => .clamp i
  | .minimum i j => .minimum i j
  | .maximum i j => .maximum i j
  | .neg i => .neg i

@[simp] private theorem Gate.renameInputs_readCount {j : ℕ} (g : Gate U j) (inputAt : U → V) :
    (g.renameInputs inputAt).readCount = g.readCount := by
  cases g <;> rfl

@[simp] private theorem Gate.renameInputs_parameters {j : ℕ} (g : Gate U j) (inputAt : U → V) :
    (g.renameInputs inputAt).parameters = g.parameters := by
  cases g <;> rfl

/-- Change the input coordinates while retaining the same gates, references and coefficients. -/
def Circuit.renameInputs (C : Circuit U s) (inputAt : U → V) : Circuit V s :=
  ⟨fun g => (C.gates g).renameInputs inputAt, C.output⟩

@[simp] theorem Circuit.renameInputs_output (C : Circuit U s) (inputAt : U → V) :
    (C.renameInputs inputAt).output = C.output := rfl

@[simp] theorem Circuit.renameInputs_readCount (C : Circuit U s) (inputAt : U → V) :
    (C.renameInputs inputAt).readCount = C.readCount := by
  simp only [Circuit.readCount, Circuit.renameInputs, Gate.renameInputs_readCount]

@[simp] theorem Circuit.renameInputs_parameters (C : Circuit U s) (inputAt : U → V) :
    (C.renameInputs inputAt).parameters = C.parameters := by
  simp only [Circuit.parameters, Circuit.renameInputs, Gate.renameInputs_parameters]

theorem eval_renameInputs (C : Circuit U s) (inputAt : U → V) (w : V → ℝ) (g : Fin s) :
    eval (C.renameInputs inputAt) w g = eval C (w ∘ inputAt) g := by
  have prior (i : Fin g.val) : eval (C.renameInputs inputAt) w (child g i) =
      eval C (w ∘ inputAt) (child g i) := eval_renameInputs C inputAt w (child g i)
  have shape : (C.renameInputs inputAt).gates g = (C.gates g).renameInputs inputAt := rfl
  conv_lhs => rw [eval, shape]
  conv_rhs => rw [eval]
  cases C.gates g <;> simp [Gate.renameInputs, prior]
termination_by g.val
decreasing_by exact child_lt _ _

theorem descriptionBound_renameInputs {C : Circuit U s} {S : ℕ} (bound : DescriptionBound C S)
    (inputAt : U → V) : DescriptionBound (C.renameInputs inputAt) S :=
  ⟨bound.gates, by simpa only [Circuit.renameInputs_readCount] using bound.references,
    by simpa only [Circuit.renameInputs_parameters] using bound.denominatorBits,
    fun a ha => bound.numeratorAbs a (by simpa only [Circuit.renameInputs_parameters] using ha)⟩

theorem descriptionBound_le {C : Circuit V s} {S T : ℕ} (bound : DescriptionBound C S) (le : S ≤ T) :
    DescriptionBound C T :=
  ⟨bound.gates.trans le, bound.references.trans le, bound.denominatorBits.trans le,
    fun a ha => (bound.numeratorAbs a ha).trans (Nat.pow_le_pow_right (by decide) le)⟩

/-- Sum independent programs whose input coordinates are drawn from a common input. -/
theorem exists_circuit_sum_on {n : ℕ} (Inputs : Fin n → Type) (inputAt : ∀ i, Inputs i → V)
    (S : ℕ) (f : Fin n → (V → ℝ) → ℝ) (domain : (V → ℝ) → Prop)
    (parts : ∀ i, ∃ (s : ℕ) (C : Circuit (Inputs i) s), DescriptionBound C S ∧
      ∀ w, domain w → eval C (w ∘ inputAt i) C.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C (n*(S+3)+1) ∧
      ∀ w, domain w → eval C w C.output = ∑ i, f i w := by
  apply exists_circuit_sum n S f domain
  intro i
  obtain ⟨m, C, cost, computes⟩ := parts i
  refine ⟨m, C.renameInputs (inputAt i), descriptionBound_renameInputs cost (inputAt i), ?_⟩
  intro w within
  rw [Circuit.renameInputs_output, eval_renameInputs]
  exact computes w within

noncomputable def componentSumPolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X * (p + 3) + 1

@[simp] theorem componentSumPolynomial_eval (p : Polynomial ℕ) (T : ℕ) :
    (componentSumPolynomial p).eval T = T*(p.eval T+3)+1 := by
  simp [componentSumPolynomial]

/-- The number of components and each component input width can be bounded by the total row count. -/
theorem exists_polynomial_circuit_sum_on {n T : ℕ} (Inputs : Fin n → Type)
    (inputAt : ∀ i, Inputs i → V) (p : Polynomial ℕ) (sizes : Fin n → ℕ)
    (count : n ≤ T) (width : ∀ i, sizes i ≤ T)
    (f : Fin n → (V → ℝ) → ℝ) (domain : (V → ℝ) → Prop)
    (parts : ∀ i, ∃ (s : ℕ) (C : Circuit (Inputs i) s), DescriptionBound C (p.eval (sizes i)) ∧
      ∀ w, domain w → eval C (w ∘ inputAt i) C.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C ((componentSumPolynomial p).eval T) ∧
      ∀ w, domain w → eval C w C.output = ∑ i, f i w := by
  have uniform (i : Fin n) : ∃ (s : ℕ) (C : Circuit (Inputs i) s), DescriptionBound C (p.eval T) ∧
      ∀ w, domain w → eval C (w ∘ inputAt i) C.output = f i w := by
    obtain ⟨s, C, cost, computes⟩ := parts i
    exact ⟨s, C, descriptionBound_le cost (polynomial_eval_mono p (width i)), computes⟩
  obtain ⟨s, C, cost, computes⟩ := exists_circuit_sum_on Inputs inputAt (p.eval T) f domain uniform
  refine ⟨s, C, descriptionBound_le cost ?_, computes⟩
  rw [componentSumPolynomial_eval]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _

/-- One input gate computes a row weight without a rational parameter. -/
def inputCircuit (v : V) : Circuit V 1 := ⟨fun _ => .input v, 0⟩

@[simp] theorem eval_inputCircuit (v : V) (w : V → ℝ) :
    eval (inputCircuit v) w (inputCircuit v).output = w v := by
  rw [eval]
  rfl

theorem descriptionBound_inputCircuit (v : V) : DescriptionBound (inputCircuit v) 1 := by
  constructor
  · rfl
  · simp [inputCircuit, Circuit.readCount, Gate.readCount]
  · simp [inputCircuit, Circuit.parameters, Gate.parameters]
  · intro a member
    simp [inputCircuit, Circuit.parameters, Gate.parameters] at member

/-- Add the weights of forced rows to the output of an existing program. -/
theorem exists_circuit_add_input_sum {n S : ℕ} (C : Circuit V s) (bound : DescriptionBound C S)
    (inputAt : Fin n → V) :
    ∃ (t : ℕ) (D : Circuit V t), DescriptionBound D (S+4*n+4) ∧
      ∀ w, eval D w D.output = eval C w C.output + ∑ i, w (inputAt i) := by
  obtain ⟨r, P, size, computes⟩ := exists_circuit_sum n 1 (fun i w => w (inputAt i)) (fun _ => True)
    (fun i => ⟨1, inputCircuit (inputAt i), descriptionBound_inputCircuit _,
      fun w _ => eval_inputCircuit _ w⟩)
  refine ⟨s+r+1, C.add P, ?_, ?_⟩
  · have limit := DescriptionBound.add_circuits bound size
    have eq : S+(n*(1+3)+1)+3 = S+4*n+4 := by omega
    simpa only [eq] using limit
  · intro w
    rw [Circuit.eval_add, computes w trivial]

end PEqualNP.ResolutionCover.ExplicitReal
