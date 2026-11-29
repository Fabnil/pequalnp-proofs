import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- A nonnegative lower estimate with multiplicative and additive error. -/
def MixedBound (p e rounded exactValue : ℝ) : Prop :=
  0 ≤ rounded ∧ rounded ≤ exactValue ∧ exactValue ≤ p * rounded + e

theorem MixedBound.weaken {p e q d u v : ℝ} (h : MixedBound p e u v)
    (factorLe : p ≤ q) (errorLe : e ≤ d) : MixedBound q d u v :=
  ⟨h.1, h.2.1, h.2.2.trans (add_le_add (mul_le_mul_of_nonneg_right factorLe h.1) errorLe)⟩

private theorem MixedBound.weight {p e u v c : ℝ} (h : MixedBound p e u v) (hc : 0 ≤ c) :
    MixedBound p (c * e) (c * u) (c * v) := by
  refine ⟨mul_nonneg hc h.1, mul_le_mul_of_nonneg_left h.2.1 hc, ?_⟩
  calc
    c * v ≤ c * (p * u + e) := mul_le_mul_of_nonneg_left h.2.2 hc
    _ = _ := by ring

/-- A cut keeps the common multiplicative factor and weights the individual additive errors. -/
theorem affine_cut_mixed [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool) (p : ℝ)
    (E : ↥C.nonlinearGates → ℝ) (factor : 1 ≤ p) (offset : 0 ≤ AffineMonotone.cutBias C u)
    (raw : ∀ v, z (.inl v) = x v)
    (earlier : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      MixedBound p (E h) (decodeInputs C A z (.inr h))
        (AffineMonotone.eval C (MonotoneReal.binary x) h.val)) :
    MixedBound p (cutError C E u) (cutValue C A u z)
      (AffineMonotone.eval C (MonotoneReal.binary x) u) := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  let cap : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (fun _ => 0) (fun h => AffineMonotone.cutCoeff C u (.inr h) * E h)
  have coord (b : AffineMonotone.CutInputs C) :
      MixedBound p (cap b)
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
      have bound : MixedBound p 0 (ideal (.inl v)) (ideal (.inl v)) :=
        ⟨nonneg, le_rfl, by
          simpa only [one_mul, add_zero] using mul_le_mul_of_nonneg_right factor nonneg⟩
      simpa [cap] using bound.weight positive
    | inr h =>
      by_cases seen : h.val.val ≤ u.val
      · exact (earlier h seen).weight positive
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge seen)
        simp [cap, zero, MixedBound]
  rw [cutValue, ← exactCut]
  refine ⟨add_nonneg offset (Finset.sum_nonneg fun b _ => (coord b).1),
    add_le_add le_rfl (Finset.sum_le_sum fun b _ => (coord b).2.1), ?_⟩
  calc
    _ ≤ p * AffineMonotone.cutBias C u +
        ∑ b, (p * (AffineMonotone.cutCoeff C u b * decodeInputs C A z b) + cap b) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor offset)
        (Finset.sum_le_sum fun b _ => (coord b).2.2)
    _ = _ := by
      have cap_total : (∑ b, cap b) = cutError C E u := by
        simp [Fintype.sum_sum_type, cap, cutError]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, cap_total, mul_add]
      ring

theorem round_mixed_bound (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    {p e rounded exactValue : ℝ} (pNonneg : 0 ≤ p)
    (upper : rounded ≤ A.value (Fin.last (m + 1)))
    (bound : MixedBound p e rounded exactValue) :
    MixedBound (p * R) (e + p * A.value (0 : Fin (m + 1)).succ)
      (A.roundDown rounded) exactValue := by
  obtain ⟨nonneg, lower, upperError⟩ :=
    relative_roundDown_with_floor A R ratio zero spacing rounded upper bound.1
  refine ⟨nonneg, lower.trans bound.2.1, bound.2.2.trans ?_⟩
  calc
    p * rounded + e ≤ p * (R * A.roundDown rounded + A.value (0 : Fin (m + 1)).succ) + e :=
      add_le_add (mul_le_mul_of_nonneg_left upperError pNonneg) le_rfl
    _ = _ := by ring

/-- Adding nonnegative shifts before the minimum preserves a common error allowance. -/
theorem minPlus_propagate_mixed {p e u v x y a b : ℝ} (factor : 1 ≤ p)
    (firstNonneg : 0 ≤ a) (secondNonneg : 0 ≤ b)
    (left : MixedBound p e u x) (right : MixedBound p e v y) :
    MixedBound p e (AffineMonotone.minPlus a b (u, v)) (AffineMonotone.minPlus a b (x, y)) := by
  change MixedBound p e (min (u + a) (v + b)) (min (x + a) (y + b))
  refine ⟨le_min (add_nonneg left.1 firstNonneg) (add_nonneg right.1 secondNonneg),
    min_le_min (add_le_add left.2.1 le_rfl) (add_le_add right.2.1 le_rfl), ?_⟩
  have shifted {r t d : ℝ} (h : MixedBound p e r t) (hd : 0 ≤ d) :
      t + d ≤ p * (r + d) + e := by
    have scale : d ≤ p * d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor hd
    calc
      t + d ≤ (p * r + e) + p * d := add_le_add h.2.2 scale
      _ = _ := by ring
  rcases le_total (u + a) (v + b) with first | second
  · rw [min_eq_left first]
    exact (min_le_left _ _).trans (shifted left firstNonneg)
  · rw [min_eq_right second]
    exact (min_le_right _ _).trans (shifted right secondNonneg)

theorem constant_cutError_le (C : AffineMonotone.Circuit V s) (u : Fin s) (U e : ℝ)
    (coeffCap : ∀ h : ↥C.nonlinearGates, AffineMonotone.cutCoeff C u (.inr h) ≤ U)
    (eNonneg : 0 ≤ e) :
    cutError C (fun _ => e) u ≤ (C.nonlinearGates.card : ℝ) * U * e := by
  unfold cutError
  calc
    _ ≤ ∑ _ : ↥C.nonlinearGates, U * e :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (coeffCap h) eNonneg
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end PEqualNP.ResolutionCover.LevelCircuits
