import MagnitudeCompiler

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly baseline eval)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires matrix_assignment_caps)

variable {s m : ℕ}

theorem assignment_baseline_bounds (n r : ℕ) (C : Circuit (Input n r) s) (ε : ℝ)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    (r : ℝ)*(n : ℝ)-ε ≤ baseline C C.output ∧
      baseline C C.output ≤ (r : ℝ)*(n : ℝ)+ε := by
  let x : (Fin n × Fin n) → Bool := fun _ => true
  have perfect : BipartitePerfect x := ⟨Equiv.refl _, fun _ => rfl⟩
  have capped : AtMostMatched n x := by
    intro p
    simp [x]
  have input : MonotoneReal.inputWeights (matrixWires n r) x = (fun _ => (1 : ℝ)) := by
    funext e
    rfl
  have caps := matrix_assignment_caps n r n (fun w => eval C w C.output) ε approx x
  rw [input] at caps
  exact ⟨caps.1 perfect, caps.2 capped⟩

/-- The perfect and capped assignment cases stay separated after both the
relative and additive errors of the bounded-magnitude compiler. -/
theorem mixed_deficit_assignment_gap (n r q : ℕ) (C : Circuit (Input n r) s)
    (maxOnly : MaxOnly C) (A : Alphabet (m+1)) (R Λ U : ℝ) (uNonneg : 0 ≤ U)
    (coefficients : BoundedCutCoefficients C.deficit U)
    (factor : 1 ≤ R) (factorCap : R^(2*C.deficit.nonlinearGates.card) ≤ Λ)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (top : cutMagnitude C.deficit U^C.deficit.nonlinearGates.card ≤ A.value (Fin.last (m+1)))
    (ε : ℝ)
    (gap : (baseline C C.output - (r : ℝ)*(n : ℝ) + ε) * R^(2*C.deficit.nonlinearGates.card) +
      2*Λ*A.value (0 : Fin (m+1)).succ * cutMagnitude C.deficit U^(C.deficit.nonlinearGates.card+1) <
      baseline C C.output - (r : ℝ)*(q : ℝ) - ε)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    ∃ P : Program (Input n r) C.deficit.nonlinearGates (m+1),
      ∀ x : (Fin n × Fin n) → Bool,
        (BipartitePerfect x → P.eval (fun e => !(x e.2)) = false) ∧
        (AtMostMatched q x → P.eval (fun e => !(x e.2)) = true) := by
  let a := C.deficit.nonlinearGates.card
  let p := R^(2*a)
  let e := 2*Λ*A.value (0 : Fin (m+1)).succ * cutMagnitude C.deficit U^(a+1)
  let low := baseline C C.output - (r : ℝ)*(n : ℝ) + ε
  let high := baseline C C.output - (r : ℝ)*(q : ℝ) - ε
  have positive : 0 < p := pow_pos (zero_lt_one.trans_le factor) _
  have separated : low < (high-e)/p := by
    apply (lt_div_iff₀ positive).mpr
    change low*p+e < high at gap
    linarith only [gap]
  let θ := (low + (high-e)/p)/2
  have lower : low < θ := by dsimp only [θ]; linarith only [separated]
  have upper : θ < (high-e)/p := by dsimp only [θ]; linarith only [separated]
  refine ⟨roundedCompile C.deficit A θ, fun x => ?_⟩
  let bits : Input n r → Bool := fun i => !(x i.2)
  have estimate : MixedBound p e (roundedValue C.deficit A θ bits)
      (eval C.deficit (MonotoneReal.binary bits) C.deficit.output) :=
    mixed_deficit_compilation C maxOnly A θ R Λ U uNonneg coefficients factor factorCap zero spacing top bits
  have caps := assignment_deficit_caps n r q C maxOnly ε approx x
  have accept := roundedCompile_accept C.deficit A θ bits
  constructor
  · intro perfect
    apply Bool.eq_false_iff.mpr
    intro passes
    exact (not_le_of_gt ((estimate.2.1.trans (caps.1 perfect)).trans_lt lower)) (accept.mp passes)
  · intro capped
    apply accept.mpr
    apply upper.le.trans
    apply (div_le_iff₀ positive).mpr
    have limit := (caps.2 capped).trans estimate.2.2
    rw [mul_comm (roundedValue C.deficit A θ bits) p]
    linarith only [limit]

end PEqualNP.ResolutionCover.LevelCircuits
