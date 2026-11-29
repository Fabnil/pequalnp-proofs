import AffineLevelCompilation
import DirectedAssignmentGap

namespace PEqualNP.ResolutionCover.LevelCircuits

/-- On a replicated matrix, thresholding the assignment approximation yields
the exact bipartite perfect matching predicate. The program has the slot
bounds in `card_thresholdSlots` and `card_clauseSlots`. -/
theorem compile_bipartite_perfect (n r : ℕ) {s m : ℕ}
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (ε : ℝ) (gap : 2*ε < (r : ℝ))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool, P.eval (fun p => x p.2) = true ↔ Assignment.BipartitePerfect x := by
  let θ := (r : ℝ)*(n : ℝ)-(r : ℝ)/2
  refine ⟨compile C A θ, fun x => ?_⟩
  rw [compile_eval C A θ bounded, decide_eq_true_eq]
  have wires : MonotoneReal.binary (fun p : Assignment.Input n r => x p.2) =
      MonotoneReal.inputWeights (Assignment.matrixWires n r) x := rfl
  rw [wires]
  exact Assignment.matrix_assignment_threshold n r (fun w => AffineMonotone.eval C w C.output) ε gap approx x

/-- For the matching promise, a negative input with at most q usable rows in
each permutation leaves an additive gap of r(n-q). -/
theorem compile_bipartite_assignment_gap (n r q : ℕ) {s m : ℕ}
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (ε : ℝ) (gap : 2*ε < (r : ℝ)*((n : ℝ)-(q : ℝ)))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool,
        (Assignment.BipartitePerfect x → P.eval (fun p => x p.2) = true) ∧
        (Assignment.AtMostMatched q x → P.eval (fun p => x p.2) = false) := by
  let θ := (r : ℝ)*((n : ℝ)+(q : ℝ))/2
  refine ⟨compile C A θ, fun x => ?_⟩
  rw [compile_eval C A θ bounded]
  have wires : MonotoneReal.binary (fun p : Assignment.Input n r => x p.2) =
      MonotoneReal.inputWeights (Assignment.matrixWires n r) x := rfl
  rw [wires]
  obtain ⟨positive, negative⟩ := Assignment.matrix_assignment_gap n r q
    (fun w => AffineMonotone.eval C w C.output) ε gap approx x
  constructor
  · intro yes
    have above : θ ≤ AffineMonotone.eval C (MonotoneReal.inputWeights (Assignment.matrixWires n r) x)
        C.output := positive yes
    simp [above]
  · intro no
    have below : AffineMonotone.eval C (MonotoneReal.inputWeights (Assignment.matrixWires n r) x)
        C.output < θ := negative no
    simp [not_le_of_gt below]

end PEqualNP.ResolutionCover.LevelCircuits
