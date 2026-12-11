import Mathlib

namespace ForklessImmersion

/-- The physical side of a paired variable and the raw incidence sign on that side. -/
abbrev Port := Bool × Bool

/-- A phase flips both signs of its second physical side together. -/
def sign (phase : Bool) (port : Port) : Bool :=
  Bool.xor port.2 (phase && port.1)

/-- At a mixed block, every turn through two distinct incidences is possible. -/
theorem one_turn :
    ∀ a b : Port, a ≠ b → ∃ phase : Bool, sign phase a ≠ sign phase b := by
  decide

/-- At a mixed/mixed block, the same phase realizes both of any two disjoint turns. -/
theorem two_turns :
    ∀ a b c d : Port, [a, b, c, d].Nodup →
      ∃ phase : Bool, sign phase a ≠ sign phase b ∧ sign phase c ≠ sign phase d := by
  decide

/-- A clause is the disjunction of its two signed endpoint tests. -/
def Clause {V : Type*} (truth : V → Bool) (u : V) (a : Bool) (v : V) (b : Bool) : Prop :=
  truth u = a ∨ truth v = b

/-- The same truth assignment may also satisfy clauses of other paths through `v`. -/
theorem resolve_turn {V : Type*} (truth : V → Bool) {u v w : V} {a b c d : Bool}
    (opposite : b ≠ c) (left : Clause truth u a v b) (right : Clause truth v c w d) :
    Clause truth u a w d := by
  rcases left with h | h
  · exact Or.inl h
  rcases right with k | k
  · exact (opposite (h.symm.trans k)).elim
  · exact Or.inr k

/-- Chains encode consecutive clauses with opposite signs at every internal turn.
    The labels need not be distinct, and may also belong to other chains. -/
inductive ClauseChain {V : Type*} (truth : V → Bool) : V → Bool → V → Bool → Prop where
  | edge {u v : V} {a b : Bool} (clause : Clause truth u a v b) :
      ClauseChain truth u a v b
  | extend {u v w : V} {a b c d : Bool} (before : ClauseChain truth u a v b)
      (opposite : b ≠ c) (last : Clause truth v c w d) : ClauseChain truth u a w d

theorem chain_entails {V : Type*} (truth : V → Bool) {u v : V} {a b : Bool}
    (chain : ClauseChain truth u a v b) : Clause truth u a v b := by
  induction chain with
  | edge clause => exact clause
  | extend _ opposite last entailsPrefix => exact resolve_turn truth opposite entailsPrefix last

end ForklessImmersion

#print axioms ForklessImmersion.one_turn
#print axioms ForklessImmersion.two_turns
#print axioms ForklessImmersion.chain_entails
