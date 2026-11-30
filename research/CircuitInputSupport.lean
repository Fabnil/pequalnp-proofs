import ExplicitRealBasis

namespace PEqualNP.ResolutionCover.ExplicitReal

open scoped BigOperators

variable {V : Type} {s : ℕ}

private def Gate.inputCoordinates {j : ℕ} : Gate V j → Finset V
  | .input v => {v}
  | _ => ∅

private theorem mem_gate_inputCoordinates {j : ℕ} (g : Gate V j) (v : V) :
    v ∈ g.inputCoordinates ↔ g = .input v := by
  cases g <;> simp [Gate.inputCoordinates, eq_comm]

variable [DecidableEq V]

/-- The coordinates named by input gates anywhere in the circuit. -/
def Circuit.inputCoordinates (C : Circuit V s) : Finset V :=
  Finset.univ.biUnion fun g : Fin s => (C.gates g).inputCoordinates

theorem mem_inputCoordinates (C : Circuit V s) (v : V) :
    v ∈ C.inputCoordinates ↔ ∃ g : Fin s, C.gates g = .input v := by
  simp only [Circuit.inputCoordinates, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_gate_inputCoordinates]

theorem inputCoordinates_card_le (C : Circuit V s) : C.inputCoordinates.card ≤ s := by
  calc
    _ ≤ ∑ g : Fin s, ((C.gates g).inputCoordinates).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin s, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro g _
      cases C.gates g <;> simp [Gate.inputCoordinates]
    _ = s := by simp

/-- Agreement on the input coordinates implies agreement at every gate. -/
theorem eval_eq_of_inputs_eq (C : Circuit V s) (w z : V → ℝ)
    (same : ∀ v ∈ C.inputCoordinates, w v = z v) (g : Fin s) : eval C w g = eval C z g := by
  have prior (a : Fin g.val) : eval C w (child g a) = eval C z (child g a) :=
    eval_eq_of_inputs_eq C w z same (child g a)
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases shape : C.gates g with
  | input v => exact same v ((mem_inputCoordinates C v).mpr ⟨g, shape⟩)
  | affine _ _ => simp only [prior]
  | clamp _ => simp only [prior]
  | minimum _ _ => simp only [prior]
  | maximum _ _ => simp only [prior]
  | neg _ => simp only [prior]
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.ExplicitReal
