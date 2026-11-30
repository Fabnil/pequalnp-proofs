import RawEdgeCompiler

namespace PEqualNP.PaddedClique.RawEdgeCompiler

open PEqualNP.Outside.L_lib_823
open PEqualNP.MonotoneMatching (Edge)
open Polynomial
open RawCliqueGraph BoundedCursor FiniteScan VertexSignals

private noncomputable def statePolynomial : Polynomial ℕ := 6 * (X+2)^2

/-- Replace division by two and the number of upper-triangular positions by
polynomial upper bounds in the proven edge-encoder gate count. -/
noncomputable def encoderPolynomial : Polynomial ℕ :=
  (X+1) * (statePolynomial*(6*statePolynomial+1)) +
    (((X+2)*3)*(X+2)) * (2*statePolynomial+X*(X+4)+7) +
    ((X+1) * C (stepCost CanonicalGuard.WellFormed.WS+stepCost GuardCircuit.WidthState)+6) +
    (((X+2)*3)^2)*(5*X+20)

private theorem card_states (n : ℕ) : Fintype.card (State n) = 6*(n+2)^2 := by
  simp [State, Fintype.card_prod, Fintype.card_option, pow_two]
  ring

private theorem state_step_cost (n : ℕ) : stepCost (State n) = (6*(n+2)^2)*(6*(6*(n+2)^2)+1) := by
  rw [stepCost, Fintype.card_prod (State n) Bool, Fintype.card_bool, card_states]
  ring

private theorem card_vertex_fields (n : ℕ) : Fintype.card (Vertex n × Field n) = ((n+2)*3)*(n+2) := by
  simp [Vertex, VertexSignals.Field, Fintype.card_prod, Fintype.card_option]

private theorem vertex_cost_bound (n : ℕ) : vertexCost n ≤ 2*(6*(n+2)^2)+n*(n+4)+7 := by
  unfold vertexCost padCost slotCost
  rw [card_states]
  have bound := Nat.mul_le_mul_right (n+4) (Nat.div_le_self n 2)
  omega

private theorem card_edges_le (n : ℕ) : Fintype.card (Edge ((n+2)*3)) ≤ ((n+2)*3)^2 := by
  have bound := Fintype.card_le_of_injective (fun e : Edge ((n+2)*3) => e.val) Subtype.val_injective
  simpa [pow_two, Fintype.card_prod] using bound

theorem encoderCost_le (n : ℕ) : encoderCost n ≤ encoderPolynomial.eval n := by
  have vertices : Fintype.card (Vertex n × Field n)*vertexCost n ≤
      (((n+2)*3)*(n+2))*(2*(6*(n+2)^2)+n*(n+4)+7) := by
    rw [card_vertex_fields]
    exact Nat.mul_le_mul_left _ (vertex_cost_bound n)
  have edges : Fintype.card (Edge ((n+2)*3))*(5*n+20) ≤ (((n+2)*3)^2)*(5*n+20) :=
    Nat.mul_le_mul_right _ (card_edges_le n)
  unfold encoderCost
  calc
    _ ≤ (n+1)*stepCost (State n) + (((n+2)*3)*(n+2))*(2*(6*(n+2)^2)+n*(n+4)+7) +
          guardCost n + (((n+2)*3)^2)*(5*n+20) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl vertices) le_rfl) edges
    _ = encoderPolynomial.eval n := by
      simp [encoderPolynomial, statePolynomial, state_step_cost, guardCost]

theorem polynomial_rawEdgeSlice (n : ℕ) :
    Cmp (Fin n) (Edge ((n+2)*3)) (encoderPolynomial.eval n) (rawEdgeSlice n) :=
  (cmp_rawEdgeSlice n).mono (encoderCost_le n)

end PEqualNP.PaddedClique.RawEdgeCompiler
