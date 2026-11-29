import RoundingError
import AssignmentCaps

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {s m : ℕ}

/-- The error allowance at the affine output can be combined with the
assignment approximation error before testing the perfect versus capped gap. -/
theorem rounded_bipartite_assignment_gap (n r q : ℕ)
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) (certificate : RoundingCertificate C A δ E K)
    (ε : ℝ) (gap : 2 * (ε + cutError C E C.output) < (r : ℝ) * ((n : ℝ) - (q : ℝ)))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool,
        (Assignment.BipartitePerfect x → P.eval (fun e => x e.2) = true) ∧
        (Assignment.AtMostMatched q x → P.eval (fun e => x e.2) = false) := by
  let θ := (r : ℝ) * ((n : ℝ) + (q : ℝ)) / 2
  refine ⟨roundedCompile C A θ, fun x => ?_⟩
  let bits : Assignment.Input n r → Bool := fun e => x e.2
  let w := MonotoneReal.inputWeights (Assignment.matrixWires n r) x
  let y := roundedValue C A θ bits
  have err : |y - AffineMonotone.eval C w C.output| ≤ cutError C E C.output :=
    rounded_error C A θ δ E K certificate bits
  obtain ⟨errorLower, errorUpper⟩ := abs_le.mp err
  obtain ⟨positive, negative⟩ := Assignment.matrix_assignment_caps n r q _ ε approx x
  have test := roundedCompile_accept C A θ bits
  constructor
  · intro perfect
    apply test.2
    have low := positive perfect
    change θ ≤ y
    dsimp [θ] at *
    linarith [low]
  · intro capped
    apply Bool.eq_false_iff.mpr
    intro accepts
    have above := test.1 accepts
    have high := negative capped
    change θ ≤ y at above
    dsimp [θ] at *
    linarith [high]

end PEqualNP.ResolutionCover.LevelCircuits
