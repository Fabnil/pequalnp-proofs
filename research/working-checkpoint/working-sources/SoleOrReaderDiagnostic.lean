import Mathlib.Data.Finset.Card

namespace SoleOrNeighborSupport

variable {V : Type} [DecidableEq V]

def ContainsEdge (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, E u v

def Fits (E : V → V → Prop) (N : Finset V) (h : Finset V → Bool)
    (suffix : Bool → Finset V → Bool) : Prop :=
  ∀ b S, suffix (b || h S) S = true ↔ ContainsEdge E S ∨ (b = true ∧ ¬Disjoint N S)

private theorem separate {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (active : h S = true) (independent : ¬ContainsEdge E S) : Disjoint N S := by
  classical
  by_contra overlap
  have yes : suffix true S = true := (fit true S).2 (Or.inr ⟨rfl, overlap⟩)
  have falseCase : suffix (false || h S) S = true := by
    simpa only [Bool.false_or, active] using yes
  rcases (fit false S).1 falseCase with hit | ⟨bad, _⟩
  · exact independent hit
  · exact Bool.false_ne_true bad

end SoleOrNeighborSupport
