import RoundedMonotoneAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- A rounded nonnegative signal underestimates the exact one by at most a factor. -/
def RelativeBound (factor rounded exactValue : ℝ) : Prop :=
  0 ≤ rounded ∧ rounded ≤ exactValue ∧ exactValue ≤ factor * rounded

theorem RelativeBound.weaken {p q u v : ℝ} (h : RelativeBound p u v) (le : p ≤ q) :
    RelativeBound q u v :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right le h.1)⟩

private theorem RelativeBound.weight {p u v c : ℝ} (h : RelativeBound p u v) (hc : 0 ≤ c) :
    RelativeBound p (c * u) (c * v) := by
  refine ⟨mul_nonneg hc h.1, mul_le_mul_of_nonneg_left h.2.1 hc, ?_⟩
  calc
    c * v ≤ c * (p * u) := mul_le_mul_of_nonneg_left h.2.2 hc
    _ = _ := by ring

/-- Nonnegative affine forms preserve a common factor. Later coordinates may
be arbitrary because their coefficients in the cut are zero. -/
theorem affine_cut_relative [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool)
    (p : ℝ) (factor : 1 ≤ p) (offset : 0 ≤ AffineMonotone.cutBias C u)
    (raw : ∀ v, z (.inl v) = x v)
    (earlier : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      RelativeBound p (decodeInputs C A z (.inr h))
        (AffineMonotone.eval C (MonotoneReal.binary x) h.val)) :
    RelativeBound p (cutValue C A u z) (AffineMonotone.eval C (MonotoneReal.binary x) u) := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  have coord (b : AffineMonotone.CutInputs C) :
      RelativeBound p
        (AffineMonotone.cutCoeff C u b * decodeInputs C A z b)
        (AffineMonotone.cutCoeff C u b * ideal b) := by
    have positive := AffineMonotone.cutCoeff_nonneg C u b
    cases b with
    | inl v =>
      have same : decodeInputs C A z (.inl v) = ideal (.inl v) := by
        simp [decodeInputs, ideal, MonotoneReal.binary, raw]
      rw [same]
      have nonneg : 0 ≤ ideal (.inl v) := by
        cases bit : x v <;> simp [ideal, MonotoneReal.binary, MonotoneReal.bitValue, bit]
      have bound : RelativeBound p (ideal (.inl v)) (ideal (.inl v)) :=
        ⟨nonneg, le_rfl, by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor nonneg⟩
      exact bound.weight positive
    | inr h =>
      by_cases seen : h.val.val ≤ u.val
      · exact (earlier h seen).weight positive
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge seen)
        simp [zero, RelativeBound]
  rw [cutValue, ← exactCut]
  refine ⟨add_nonneg offset (Finset.sum_nonneg fun b _ => (coord b).1),
    add_le_add le_rfl (Finset.sum_le_sum fun b _ => (coord b).2.1), ?_⟩
  calc
    _ ≤ p * AffineMonotone.cutBias C u +
        ∑ b, p * (AffineMonotone.cutCoeff C u b * decodeInputs C A z b) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor offset)
        (Finset.sum_le_sum fun b _ => (coord b).2.2)
    _ = _ := by rw [mul_add, Finset.mul_sum]

/-- A positive binary operation is subhomogeneous on the nonnegative quadrant. -/
structure PositiveScale (f : ℝ × ℝ → ℝ) : Prop where
  atZero : 0 ≤ f (0, 0)
  scale : ∀ (p u v : ℝ), 1 ≤ p → 0 ≤ u → 0 ≤ v →
    f (p * u, p * v) ≤ p * f (u, v)

theorem PositiveScale.propagate {f : ℝ × ℝ → ℝ} (hf : PositiveScale f)
    (mono : Monotone f) {p : ℝ} (factor : 1 ≤ p) {u v x y : ℝ}
    (left : RelativeBound p u x) (right : RelativeBound p v y) :
    RelativeBound p (f (u, v)) (f (x, y)) := by
  refine ⟨hf.atZero.trans (mono ⟨left.1, right.1⟩), mono ⟨left.2.1, right.2.1⟩, ?_⟩
  exact (mono ⟨left.2.2, right.2.2⟩).trans (hf.scale p u v factor left.1 right.1)

end PEqualNP.ResolutionCover.LevelCircuits
