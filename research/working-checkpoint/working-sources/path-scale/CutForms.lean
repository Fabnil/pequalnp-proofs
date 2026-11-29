import PositiveCap

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V G : Type}

/-- A nonnegative affine operand in a circuit cut at its minima. -/
structure CutForm (V G : Type) where
  offset : ℝ
  raw : V → ℝ
  prior : G → ℝ
  offset_nonneg : 0 ≤ offset
  raw_nonneg : ∀ v, 0 ≤ raw v
  prior_nonneg : ∀ h, 0 ≤ prior h

noncomputable def CutForm.eval [Fintype V] [Fintype G] (F : CutForm V G)
    (x : V → Bool) (y : G → ℝ) : ℝ :=
  F.offset + (∑ v, F.raw v * MonotoneReal.bitValue (x v)) + ∑ h, F.prior h * y h

private theorem bit_nonneg (b : Bool) : 0 ≤ MonotoneReal.bitValue b := by
  cases b <;> simp [MonotoneReal.bitValue]

theorem CutForm.eval_nonneg [Fintype V] [Fintype G] (F : CutForm V G)
    (x : V → Bool) (y : G → ℝ) (available : ∀ h, 0 ≤ y h) : 0 ≤ F.eval x y :=
  add_nonneg (add_nonneg F.offset_nonneg
    (Finset.sum_nonneg fun v _ => mul_nonneg (F.raw_nonneg v) (bit_nonneg (x v))))
    (Finset.sum_nonneg fun h _ => mul_nonneg (F.prior_nonneg h) (available h))

def CutForm.rescalesBetween (F : CutForm V G) (factor : ℝ) (scale : G → ℝ) (ρ : ℝ) : Prop :=
  ∀ h, F.prior h = 0 ∨ 1 ≤ factor*F.prior h/scale h ∧ factor*F.prior h/scale h ≤ ρ

/-- Change units at the prior minima, and cap the raw Boolean weights and offset. -/
noncomputable def CutForm.rescaleCap (F : CutForm V G) (T factor : ℝ)
    (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ) (positive : ∀ h, 0 < scale h) :
    CutForm V G where
  offset := cap T (factor*F.offset)
  raw := fun v => cap T (factor*F.raw v)
  prior := fun h => factor*F.prior h/scale h
  offset_nonneg := le_min cutoff (mul_nonneg unit F.offset_nonneg)
  raw_nonneg := fun v => le_min cutoff (mul_nonneg unit (F.raw_nonneg v))
  prior_nonneg := fun h => div_nonneg (mul_nonneg unit (F.prior_nonneg h)) (positive h).le

/-- Boolean raw weights can be capped individually. The scaled prior
coefficients that are nonzero must be at least one so that a capped prior
value still saturates its contribution. -/
theorem CutForm.cap_rescale_eq [Fintype V] [Fintype G] (F : CutForm V G)
    (T factor ρ : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ)
    (positive : ∀ h, 0 < scale h) (weights : F.rescalesBetween factor scale ρ)
    (x : V → Bool) (y z : G → ℝ) (hy : ∀ h, 0 ≤ y h) (hz : ∀ h, 0 ≤ z h)
    (agree : ∀ h, cap T (scale h*y h) = cap T (z h)) :
    cap T (factor*F.eval x y) = cap T ((F.rescaleCap T factor cutoff unit scale positive).eval x z) := by
  let K := F.rescaleCap T factor cutoff unit scale positive
  have rawEq : cap T (∑ v, (factor*F.raw v)*MonotoneReal.bitValue (x v)) =
      cap T (∑ v, K.raw v*MonotoneReal.bitValue (x v)) := by
    refine cap_sum Finset.univ cutoff
      (fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
      (fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v))) ?_
    intro v _
    exact cap_weightedBit T _ _
  have priorEq : cap T (∑ h, (factor*F.prior h)*y h) = cap T (∑ h, K.prior h*z h) := by
    refine cap_sum Finset.univ cutoff
      (fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h))
      (fun h _ => mul_nonneg (K.prior_nonneg h) (hz h)) ?_
    intro h _
    rcases weights h with zero | ⟨gain, _⟩
    · simp [K, CutForm.rescaleCap, zero]
    · have cancellation : (factor*F.prior h)*y h = K.prior h*(scale h*y h) := by
        dsimp [K, CutForm.rescaleCap]
        field_simp [(positive h).ne']
      rw [cancellation]
      exact cap_mul_congr cutoff (mul_nonneg (positive h).le (hy h)) (hz h) gain (agree h)
  have offsetEq : cap T (factor*F.offset) = cap T K.offset := by
    simp [K, CutForm.rescaleCap, cap]
  unfold CutForm.eval
  simp only [mul_add, Finset.mul_sum, ← mul_assoc factor]
  apply cap_add_congr cutoff
  · exact add_nonneg (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h)
  · exact add_nonneg K.offset_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v)))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (K.prior_nonneg h) (hz h)
  · exact cap_add_congr cutoff (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
      K.offset_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v)))
      offsetEq rawEq
  · exact priorEq

end PEqualNP.ResolutionCover.PathScale
