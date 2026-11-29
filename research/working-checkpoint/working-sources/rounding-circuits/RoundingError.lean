import RoundedCircuitSemantics

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- The error from the nonlinear coordinates of an affine cut, weighted by
their coefficients in that cut. -/
noncomputable def cutError (C : AffineMonotone.Circuit V s)
    (E : ↥C.nonlinearGates → ℝ) (u : Fin s) : ℝ :=
  ∑ h, AffineMonotone.cutCoeff C u (.inr h) * E h

private theorem affine_cut_error [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool)
    (E : ↥C.nonlinearGates → ℝ) (raw : ∀ v, z (.inl v) = x v)
    (errors : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      |decodeInputs C A z (.inr h) - AffineMonotone.eval C (MonotoneReal.binary x) h.val| ≤ E h) :
    |cutValue C A u z - AffineMonotone.eval C (MonotoneReal.binary x) u| ≤ cutError C E u := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  let diff (b : AffineMonotone.CutInputs C) := decodeInputs C A z b - ideal b
  let cap : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (fun _ => 0) (fun h => AffineMonotone.cutCoeff C u (.inr h) * E h)
  have perCoord (b : AffineMonotone.CutInputs C) :
      |AffineMonotone.cutCoeff C u b * diff b| ≤ cap b := by
    cases b with
    | inl v =>
      have zero : diff (.inl v) = 0 := by simp [diff, ideal, decodeInputs, MonotoneReal.binary, raw]
      simp [zero, cap]
    | inr h =>
      by_cases earlier : h.val.val ≤ u.val
      · rw [abs_mul, abs_of_nonneg (AffineMonotone.cutCoeff_nonneg C u _)]
        exact mul_le_mul_of_nonneg_left (errors h earlier) (AffineMonotone.cutCoeff_nonneg C u _)
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge earlier)
        simp [cap, zero]
  have diffCut :
      cutValue C A u z - AffineMonotone.eval C (MonotoneReal.binary x) u =
        ∑ b, AffineMonotone.cutCoeff C u b * diff b := by
    rw [← exactCut, cutValue]
    simp only [diff, mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    _ = |∑ b, AffineMonotone.cutCoeff C u b * diff b| := by rw [diffCut]
    _ ≤ ∑ b, |AffineMonotone.cutCoeff C u b * diff b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, cap b := Finset.sum_le_sum fun b _ => perCoord b
    _ = cutError C E u := by simp [Fintype.sum_sum_type, cap, cutError]

def Within (A : Alphabet m) (u : ℝ) : Prop :=
  A.value 0 ≤ u ∧ u ≤ A.value (Fin.last m)

/-- The mesh covers the true nonlinear operands and answers on binary inputs.
Each local error allowance pays for both rounds and for the errors inherited
from the nonlinear coordinates of each operand. -/
structure RoundingCertificate (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) : Prop where
  meshNonneg : 0 ≤ δ
  spacing : ∀ i : Fin m, A.delta i ≤ δ
  gainNonneg : ∀ g, 0 ≤ K g
  boundary : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) g.val)
  lipschitz : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    ∀ p q : ℝ × ℝ, |f p - f q| ≤ K g * max (|p.1 - q.1|) (|p.2 - q.2|)
  allowance : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    δ + K g * (δ + max (cutError C E (AffineMonotone.child g.val l))
      (cutError C E (AffineMonotone.child g.val r))) ≤ E g

private theorem nonlinear_gate (C : AffineMonotone.Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

/-- The Boolean table compiler approximates the original affine output with
error bounded by the weighted nonlinear allowances at the final cut. -/
theorem rounded_error [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (θ δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) (certificate : RoundingCertificate C A δ E K)
    (x : V → Bool) :
    |roundedValue C A θ x - AffineMonotone.eval C (MonotoneReal.binary x) C.output| ≤
      cutError C E C.output := by
  let P := roundedCompile C A θ
  let ideal := AffineMonotone.eval C (MonotoneReal.binary x)
  have localError : ∀ g : ↥C.nonlinearGates,
      |decodeInputs C A (P.finalBits x) (.inr g) - ideal g.val| ≤ E g := by
    suffices ∀ k : ℕ, ∀ g : ↥C.nonlinearGates, g.val.val = k →
        |decodeInputs C A (P.finalBits x) (.inr g) - ideal g.val| ≤ E g by
      exact fun g => this g.val.val g rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index
      obtain ⟨f, mono, l, r, gate⟩ := nonlinear_gate C g
      let z := P.priorBits x g
      have operand (i : Fin g.val.val) :
          |cutValue C A (AffineMonotone.child g.val i) z - ideal (AffineMonotone.child g.val i)| ≤
            cutError C E (AffineMonotone.child g.val i) := by
        refine affine_cut_error C A _ x z E (fun _ => rfl) ?_
        intro h seen
        have earlier := seen.trans_lt (AffineMonotone.child_lt g.val i)
        have decodePrior : decodeInputs C A z (.inr h) = decodeInputs C A (P.finalBits x) (.inr h) := by
          simp only [decodeInputs, z, Program.priorBits_inr, ite_eq_left earlier, Program.finalBits_inr]
        rw [decodePrior]
        exact ih h.val.val (index ▸ earlier) h rfl
      have actual : ideal g.val =
          f (ideal (AffineMonotone.child g.val l), ideal (AffineMonotone.child g.val r)) := by
        dsimp only [ideal]
        rw [AffineMonotone.eval, gate]
      obtain ⟨left, right, output⟩ := certificate.boundary x g f mono l r gate
      change Within A (ideal _) at output
      rw [actual] at output
      have err := binary_rounding_error A δ certificate.meshNonneg certificate.spacing f
        (K g) (certificate.gainNonneg g) (certificate.lipschitz g f mono l r gate)
        (cutValue C A (AffineMonotone.child g.val l) z) (cutValue C A (AffineMonotone.child g.val r) z)
        (ideal (AffineMonotone.child g.val l)) (ideal (AffineMonotone.child g.val r))
        left.1 left.2 right.1 right.2 output.1 output.2
      change |decodeInputs C A ((roundedCompile C A θ).finalBits x) (.inr g) - ideal g.val| ≤ E g
      rw [rounded_gate_value C A θ x g f mono l r gate, actual]
      exact err.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (max_le_max (operand l) (operand r)))
        (certificate.gainNonneg g))).trans (certificate.allowance g f mono l r gate))
  exact affine_cut_error C A C.output x (P.finalBits x) E (fun _ => rfl) (fun g _ => localError g)

end PEqualNP.ResolutionCover.LevelCircuits
