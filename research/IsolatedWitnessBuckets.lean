import Mathlib

namespace PEqualNP.Research.IsolatedWitnessBuckets

open scoped BigOperators

variable {α : Type*} [DecidableEq α]
variable {F : Type*} [Field F]

def witnessTerm (scale : Finset α → F) (value : α → F) (witness : Finset α) : F :=
  scale witness * ∏ e ∈ witness, value e

def bucketValue (witnesses : Finset (Finset α)) (weight : Finset α → ℕ)
    (scale : Finset α → F) (value : α → F) (bucket : ℕ) : F :=
  ∑ witness ∈ witnesses, if weight witness = bucket then witnessTerm scale value witness else 0

def markedBucketValue (witnesses : Finset (Finset α)) (weight : Finset α → ℕ)
    (scale : Finset α → F) (value : α → F) (bucket : ℕ) (edge : α) : F :=
  ∑ witness ∈ witnesses, if weight witness = bucket ∧ edge ∈ witness then
    witnessTerm scale value witness else 0

omit [DecidableEq α] in
private theorem witnessTerm_eq_zero_of_not_supported (scale : Finset α → F)
    (value : α → F) (witness : Finset α) (h : ¬ (∀ e ∈ witness, value e ≠ 0)) :
    witnessTerm scale value witness = 0 := by
  push Not at h
  obtain ⟨e, he, hz⟩ := h
  simp [witnessTerm, Finset.prod_eq_zero he hz]

/-- An isolated supported witness gives the whole nonzero bucket and all its marked coordinates. -/
theorem bucket_recovers_isolated_witness (witnesses : Finset (Finset α))
    (weight : Finset α → ℕ) (scale : Finset α → F) (value : α → F) (chosen : Finset α)
    (chosen_mem : chosen ∈ witnesses) (chosen_scale : scale chosen ≠ 0)
    (chosen_supported : ∀ e ∈ chosen, value e ≠ 0)
    (isolated : ∀ other ∈ witnesses, weight other = weight chosen →
      (∀ e ∈ other, value e ≠ 0) → other = chosen) :
    bucketValue witnesses weight scale value (weight chosen) ≠ 0 ∧
      ∀ e, markedBucketValue witnesses weight scale value (weight chosen) e =
        if e ∈ chosen then bucketValue witnesses weight scale value (weight chosen) else 0 := by
  have other_vanishes (other : Finset α) (mem : other ∈ witnesses) (hne : other ≠ chosen)
      (hw : weight other = weight chosen) : witnessTerm scale value other = 0 := by
    exact witnessTerm_eq_zero_of_not_supported scale value other
      (fun hs => hne (isolated other mem hw hs))
  have hvalue : bucketValue witnesses weight scale value (weight chosen) =
      witnessTerm scale value chosen := by
    unfold bucketValue
    rw [Finset.sum_eq_single_of_mem chosen chosen_mem]
    · simp
    · intro other mem hne
      by_cases hw : weight other = weight chosen
      · simp [hw, other_vanishes other mem hne hw]
      · simp [hw]
  refine ⟨?_, ?_⟩
  · rw [hvalue]
    exact mul_ne_zero chosen_scale (Finset.prod_ne_zero_iff.mpr chosen_supported)
  · intro e
    rw [hvalue]
    unfold markedBucketValue
    rw [Finset.sum_eq_single_of_mem chosen chosen_mem]
    · simp
    · intro other mem hne
      by_cases hw : weight other = weight chosen
      · simp [other_vanishes other mem hne hw]
      · simp [hw]

/-- Marking an absent edge cannot produce a nonzero value even in a non-isolated bucket. -/
theorem marked_zero_of_absent (witnesses : Finset (Finset α))
    (weight : Finset α → ℕ) (scale : Finset α → F) (value : α → F) (bucket : ℕ)
    (edge : α) (absent : value edge = 0) :
    markedBucketValue witnesses weight scale value bucket edge = 0 := by
  unfold markedBucketValue
  refine Finset.sum_eq_zero fun witness _ => ?_
  split
  · rename_i h
    simp [witnessTerm, Finset.prod_eq_zero h.2 absent]
  · rfl

def detectUnit {β R : Type*} [Fintype β] [CommRing R] (values : β → R) : R :=
  1 - ∏ k, (1 - (values k)^2)

theorem detectUnit_eq_zero {β R : Type*} [Fintype β] [CommRing R] (values : β → R)
    (all_zero : ∀ k, values k = 0) : detectUnit values = 0 := by
  simp [detectUnit, all_zero]

theorem detectUnit_eq_one {β R : Type*} [Fintype β] [CommRing R] (values : β → R)
    (k : β) (unit : (values k)^2 = 1) : detectUnit values = 1 := by
  classical
  have hzero : (∏ i, (1 - (values i)^2)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [unit, sub_self])
  simp [detectUnit, hzero]

def blend {R : Type*} [Ring R] (threshold robust exact offCube : R) : R :=
  (1 - threshold)^2 * robust + threshold^2 * (exact^2 + robust * offCube)

theorem blend_when_threshold_zero {R : Type*} [Ring R] (robust exact offCube : R) :
    blend 0 robust exact offCube = robust := by
  simp [blend]

theorem blend_when_threshold_one {R : Type*} [Ring R] (robust exact : R) :
    blend 1 robust exact 0 = exact^2 := by
  simp [blend]

/-- The blended lift has the same positive set as its robust detector. -/
theorem blend_pos_iff {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (threshold robust exact offCube : R) (robust_nonneg : 0 ≤ robust)
    (off_nonneg : 0 ≤ offCube) (negative_exact : robust = 0 → exact = 0)
    (boolean_exact : 0 < robust → offCube = 0 → exact = 1) :
    0 < blend threshold robust exact offCube ↔ 0 < robust := by
  constructor
  · intro h
    by_contra! hn
    have hz : robust = 0 := le_antisymm hn robust_nonneg
    simp [blend, hz, negative_exact hz] at h
  · intro h
    by_cases ht : threshold = 1
    · subst threshold
      by_cases ho : offCube = 0
      · simp [blend, ho, boolean_exact h ho]
      · have hprod : 0 < robust * offCube := mul_pos h (lt_of_le_of_ne off_nonneg (Ne.symm ho))
        simpa [blend] using add_pos_of_nonneg_of_pos (sq_nonneg exact) hprod
    · have hfirst : 0 < (1 - threshold)^2 * robust :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht))) h
      exact add_pos_of_pos_of_nonneg hfirst
        (mul_nonneg (sq_nonneg threshold) (add_nonneg (sq_nonneg exact)
          (mul_nonneg robust_nonneg off_nonneg)))

#print axioms bucket_recovers_isolated_witness
#print axioms marked_zero_of_absent
#print axioms detectUnit_eq_zero
#print axioms detectUnit_eq_one
#print axioms blend_when_threshold_zero
#print axioms blend_when_threshold_one
#print axioms blend_pos_iff

end PEqualNP.Research.IsolatedWitnessBuckets
