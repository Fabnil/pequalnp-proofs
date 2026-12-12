import Mathlib

namespace PEqualNP.Research.OneNegationVerifier

def literal {α : Type*} (value : α → Bool) (lit : α × Bool) : Bool :=
  if lit.2 then value lit.1 else !(value lit.1)

def railLiteral {α : Type*} (low high : α → Bool) (lit : α × Bool) : Bool :=
  if lit.2 then high lit.1 else low lit.1

def evalCNF {α : Type*} (onLiteral : α × Bool → Bool)
    (formula : List (List (α × Bool))) : Bool :=
  formula.all (fun clause => clause.any onLiteral)

def positive {α : Type*} (vars inputs : List α) (low high raw : α → Bool)
    (formula : List (List (α × Bool))) : Bool :=
  (vars.all (fun i => low i || high i)) &&
  (inputs.all (fun i => low i || raw i)) &&
  evalCNF (railLiteral low high) formula

def bad {α : Type*} (vars inputs : List α) (low high raw : α → Bool) : Bool :=
  (vars.any (fun i => low i && high i)) ||
  (inputs.any (fun i => low i && raw i))

private theorem pair_iff (a b : Bool) :
    ((a || b) = true ∧ ¬(a = true ∧ b = true)) ↔ a = !b := by
  cases a <;> cases b <;> decide

private theorem input_iff (a b x : Bool) (rails : a = !b) :
    ((a || x) = true ∧ ¬(a = true ∧ x = true)) ↔ b = x := by
  cases a <;> cases b <;> cases x <;> simp_all

/-- Dual rails replace negative literals by positive wires. One negation
of the combined failure signal enforces consistency and the external inputs. -/
theorem guard_true_iff {α : Type*} (vars inputs : List α)
    (covers : ∀ i, i ∈ vars) (low high raw : α → Bool)
    (formula : List (List (α × Bool))) :
    (positive vars inputs low high raw formula && !(bad vars inputs low high raw)) = true ↔
    (∀ i, low i = !(high i)) ∧
    (∀ i ∈ inputs, high i = raw i) ∧
    evalCNF (literal high) formula = true := by
  have hcnf (rails : ∀ i, low i = !(high i)) :
      evalCNF (railLiteral low high) formula = evalCNF (literal high) formula := by
    have hlit : railLiteral low high = literal high := by
      funext lit
      simp [railLiteral, literal, rails]
    rw [hlit]
  simp only [positive, bad, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.all_eq_true, List.any_eq_false]
  constructor
  · rintro ⟨⟨⟨varsPos, inputsPos⟩, hform⟩, varsNeg, inputsNeg⟩
    have rails (i : α) : low i = !(high i) :=
      (pair_iff _ _).mp ⟨varsPos i (covers i), varsNeg i (covers i)⟩
    refine ⟨rails, fun i hi => (input_iff _ _ _ (rails i)).mp
      ⟨inputsPos i hi, inputsNeg i hi⟩, ?_⟩
    rwa [← hcnf rails]
  · rintro ⟨rails, inputsEq, hform⟩
    have checkedInput (i : α) (hi : i ∈ inputs) :=
      (input_iff _ _ _ (rails i)).mpr (inputsEq i hi)
    exact ⟨⟨⟨fun i _ => ((pair_iff _ _).mpr (rails i)).1,
      fun i hi => (checkedInput i hi).1⟩, by rwa [hcnf rails]⟩,
      fun i _ => ((pair_iff _ _).mpr (rails i)).2, fun i hi => (checkedInput i hi).2⟩

end PEqualNP.Research.OneNegationVerifier

#print axioms PEqualNP.Research.OneNegationVerifier.guard_true_iff
