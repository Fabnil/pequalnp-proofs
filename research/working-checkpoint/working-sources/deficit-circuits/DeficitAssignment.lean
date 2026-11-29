import RelativeCompiler
import DeficitNormalization

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly baseline deficitSlack minPlus eval child)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires matrix_assignment_caps)

variable {V : Type} {s m : ℕ}

theorem minPlus_positiveScale (a b : ℝ) (leftNonneg : 0 ≤ a) (rightNonneg : 0 ≤ b) :
    PositiveScale (minPlus a b) := by
  refine ⟨?_, ?_⟩
  · simpa only [minPlus, zero_add] using le_min leftNonneg rightNonneg
  · intro p u v factor _ _
    have left : a ≤ p*a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor leftNonneg
    have right : b ≤ p*b := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor rightNonneg
    have scaleLeft : p*u+a ≤ p*(u+a) := by
      rw [mul_add]
      exact add_le_add le_rfl left
    have scaleRight : p*v+b ≤ p*(v+b) := by
      rw [mul_add]
      exact add_le_add le_rfl right
    change min (p*u+a) (p*v+b) ≤ p * min (u+a) (v+b)
    rcases le_total (u+a) (v+b) with order | order
    · rw [min_eq_left order]
      exact (min_le_left _ _).trans scaleLeft
    · rw [min_eq_right order]
      exact (min_le_right _ _).trans scaleRight

/-- All nonlinear operand and output signals of the deficit circuit fit the grid
on binary inputs, with room for the full relative factor. -/
def DeficitFitsGrid (C : Circuit V s) (A : Alphabet (m+1)) (R : ℝ) : Prop :=
  ∀ (x : V → Bool) (g : ↥C.deficit.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.deficit.gates g.val = .nonlinear f mono l r →
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) (child g.val l)) ∧
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) (child g.val r)) ∧
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) g.val)

theorem deficit_relative_certificate (C : Circuit V s) (maxOnly : MaxOnly C) (A : Alphabet (m+1))
    (R : ℝ) (factor : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (ranges : DeficitFitsGrid C A R) : RelativeCertificate C.deficit A R := by
  refine ⟨factor, zero, spacing, fun u => (AffineMonotone.deficit_cutBias_zero C u).ge, ?_, ranges⟩
  intro g f mono l r gate
  obtain ⟨same, left, right, _⟩ := AffineMonotone.deficit_nonlinear_shape C maxOnly g.val gate
  rw [same]
  exact minPlus_positiveScale _ _ left right

theorem assignment_deficit_caps (n r q : ℕ) (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (x : (Fin n × Fin n) → Bool) :
    let bits : Input n r → Bool := fun e => !(x e.2)
    (BipartitePerfect x → eval C.deficit (MonotoneReal.binary bits) C.deficit.output ≤
      baseline C C.output - (r : ℝ)*(n : ℝ) + ε) ∧
    (AtMostMatched q x → baseline C C.output - (r : ℝ)*(q : ℝ) - ε ≤
      eval C.deficit (MonotoneReal.binary bits) C.deficit.output) := by
  dsimp only
  let w := MonotoneReal.inputWeights (matrixWires n r) x
  have complements : MonotoneReal.binary (fun e : Input n r => !(x e.2)) =
      fun e => 1-w e := by
    funext e
    change MonotoneReal.bitValue (!(x e.2)) = 1-MonotoneReal.bitValue (x e.2)
    cases bit : x e.2 <;> norm_num [MonotoneReal.bitValue, bit]
  have shift : eval C.deficit (MonotoneReal.binary (fun e : Input n r => !(x e.2))) C.deficit.output =
      baseline C C.output - eval C w C.output := by
    rw [complements]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  obtain ⟨perfect, capped⟩ := matrix_assignment_caps n r q _ ε approx x
  rw [shift]
  constructor
  · intro full
    have bound : (r : ℝ)*(n : ℝ)-ε ≤ eval C w C.output := perfect full
    linarith only [bound]
  · intro few
    have bound : eval C w C.output ≤ (r : ℝ)*(q : ℝ)+ε := capped few
    linarith only [bound]

/-- Relative compilation separates perfect and capped assignments when the two
deficit bounds remain strictly separated after the full error factor. -/
theorem relative_deficit_assignment_gap (n r q : ℕ) (C : Circuit (Input n r) s)
    (maxOnly : MaxOnly C) (A : Alphabet (m+1)) (R : ℝ) (factor : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (ranges : DeficitFitsGrid C A R) (ε : ℝ)
    (gap : (baseline C C.output - (r : ℝ)*(n : ℝ) + ε) * R^(2*C.deficit.nonlinearGates.card) <
      baseline C C.output - (r : ℝ)*(q : ℝ) - ε)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    ∃ P : Program (Input n r) C.deficit.nonlinearGates (m+1),
      ∀ x : (Fin n × Fin n) → Bool,
        (BipartitePerfect x → P.eval (fun e => !(x e.2)) = false) ∧
        (AtMostMatched q x → P.eval (fun e => !(x e.2)) = true) := by
  let p := R^(2*C.deficit.nonlinearGates.card)
  let low := baseline C C.output - (r : ℝ)*(n : ℝ) + ε
  let high := baseline C C.output - (r : ℝ)*(q : ℝ) - ε
  have positive : 0 < p := pow_pos (zero_lt_one.trans_le factor) _
  have separated : low < high / p := (lt_div_iff₀ positive).mpr gap
  let θ := (low + high / p)/2
  have lower : low < θ := by dsimp only [θ]; linarith only [separated]
  have upper : θ < high / p := by dsimp only [θ]; linarith only [separated]
  have certificate := deficit_relative_certificate C maxOnly A R factor zero spacing ranges
  refine ⟨roundedCompile C.deficit A θ, fun x => ?_⟩
  let bits : Input n r → Bool := fun e => !(x e.2)
  have estimate : RelativeBound p (roundedValue C.deficit A θ bits)
      (eval C.deficit (MonotoneReal.binary bits) C.deficit.output) :=
    relative_compilation C.deficit A θ R certificate bits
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
    simpa only [mul_comm p] using (caps.2 capped).trans estimate.2.2

end PEqualNP.ResolutionCover.LevelCircuits
