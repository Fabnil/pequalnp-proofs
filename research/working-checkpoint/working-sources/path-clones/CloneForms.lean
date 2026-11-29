import PathProductAssignment

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V G : Type}

/-- A copy of a gate at one of its path products. -/
abbrev CloneIndex (products : G → Finset ℝ) := Σ h : G, ↥(products h)

/-- The operand for a copy scaled by `p`. A positive prior coefficient selects
the single copy at the corresponding product, with coefficient one. -/
noncomputable def CutForm.clonedForm (F : CutForm V G) (products : G → Finset ℝ)
    (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p) : CutForm V (CloneIndex products) where
  offset := cap T (p * F.offset)
  raw v := cap T (p * F.raw v)
  prior j := if 0 < F.prior j.1 ∧ j.2.val = p * F.prior j.1 then 1 else 0
  offset_nonneg := cap_nonneg cutoff (mul_nonneg unit F.offset_nonneg)
  raw_nonneg v := cap_nonneg cutoff (mul_nonneg unit (F.raw_nonneg v))
  prior_nonneg j := by split <;> norm_num

theorem CutForm.clonedForm_bounded (F : CutForm V G) (products : G → Finset ℝ)
    (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p) :
    (F.clonedForm products T p cutoff unit).WeightsBounded (max T 1) := by
  refine ⟨(cap_le _ _).trans (le_max_left _ _),
    fun _ => (cap_le _ _).trans (le_max_left _ _), ?_⟩
  intro j
  change (if 0 < F.prior j.1 ∧ j.2.val = p * F.prior j.1 then 1 else 0 : ℝ) ≤ max T 1
  split
  · exact le_max_right _ _
  · exact zero_le_one.trans (le_max_right _ _)

theorem CutForm.cap_clone_eq [Fintype V] [Fintype G] (F : CutForm V G)
    (products : G → Finset ℝ) (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p)
    (closure : ∀ h, 0 < F.prior h → p * F.prior h ∈ products h)
    (x : V → Bool) (y : G → ℝ) (z : CloneIndex products → ℝ)
    (hy : ∀ h, 0 ≤ y h) (hz : ∀ j, 0 ≤ z j)
    (agree : ∀ h, 0 < F.prior h → ∀ q : ↥(products h),
      cap T (q.val * y h) = cap T (z ⟨h, q⟩)) :
    cap T (p * F.eval x y) = cap T ((F.clonedForm products T p cutoff unit).eval x z) := by
  classical
  let K := F.clonedForm products T p cutoff unit
  have bit_nonneg (v : V) : 0 ≤ MonotoneReal.bitValue (x v) := by
    cases x v <;> simp [MonotoneReal.bitValue]
  have rawEq : cap T (∑ v, (p * F.raw v) * MonotoneReal.bitValue (x v)) =
      cap T (∑ v, K.raw v * MonotoneReal.bitValue (x v)) := by
    refine cap_sum Finset.univ cutoff
      (fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
      (fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v)) ?_
    intro v _
    exact cap_weightedBit T _ _
  have priorEq : cap T (∑ h, (p * F.prior h) * y h) = cap T (∑ j, K.prior j * z j) := by
    rw [Fintype.sum_sigma]
    refine cap_sum Finset.univ cutoff
      (fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h))
      (fun h _ => Finset.sum_nonneg (fun q _ => mul_nonneg (K.prior_nonneg ⟨h, q⟩) (hz ⟨h, q⟩))) ?_
    intro h _
    by_cases positive : 0 < F.prior h
    · let q₀ : ↥(products h) := ⟨p * F.prior h, closure h positive⟩
      have evaluated : (∑ q : ↥(products h), K.prior ⟨h, q⟩ * z ⟨h, q⟩) = z ⟨h, q₀⟩ := by
        rw [Finset.sum_eq_single q₀]
        · simp [K, CutForm.clonedForm, positive, q₀]
        · intro q _ different
          have distinctValue : q.val ≠ p * F.prior h := fun eq => different (Subtype.ext eq)
          simp [K, CutForm.clonedForm, distinctValue]
        · simp
      rw [evaluated]
      exact agree h positive q₀
    · have zero : F.prior h = 0 := le_antisymm (le_of_not_gt positive) (F.prior_nonneg h)
      simp [K, CutForm.clonedForm, zero]
  have offsetEq : cap T (p * F.offset) = cap T K.offset := (cap_idem T _).symm
  unfold CutForm.eval
  simp only [mul_add, Finset.mul_sum, ← mul_assoc p]
  apply cap_add_congr cutoff
  · exact add_nonneg (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h)
  · exact add_nonneg K.offset_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v))
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (K.prior_nonneg j) (hz j)
  · exact cap_add_congr cutoff (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
      K.offset_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v))
      offsetEq rawEq
  · exact priorEq

end PEqualNP.ResolutionCover.PathScale
