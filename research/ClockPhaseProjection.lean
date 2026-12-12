import Mathlib

namespace PEqualNP.Research.ClockPhaseProjection

/-- An affine Boolean selector that is zero at the lower antipode and one at the
upper antipode must select one raw clock coordinate in those orientations. -/
theorem booleanLinearProjection {F I : Type*} [Field F] [Fintype I]
    (twoNonzero : (2 : F) ≠ 0) (a : I → F)
    (atOne : (∑ i, a i) = 1)
    (boolean : ∀ x : I → Bool,
      (∑ i, if x i then a i else 0) = 0 ∨ (∑ i, if x i then a i else 0) = 1) :
    ∃ j, ∀ x : I → Bool, (∑ i, if x i then a i else 0) = if x j then 1 else 0 := by
  classical
  have singleBit (j : I) : a j = 0 ∨ a j = 1 := by
    simpa using boolean (fun i => decide (i = j))
  have atMostOne (j k : I) (distinct : j ≠ k) (jOne : a j = 1) (kOne : a k = 1) :
      False := by
    have distribute (i : I) :
        (if i = j ∨ i = k then a i else 0) =
          (if i = j then a i else 0) + (if i = k then a i else 0) := by
      by_cases hj : i = j
      · subst i
        simp [distinct]
      · simp [hj]
    have double := boolean (fun i => decide (i = j ∨ i = k))
    simp only [decide_eq_true_eq, distribute, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, jOne, kOne, one_add_one_eq_two] at double
    rcases double with zero | one
    · exact twoNonzero zero
    · have h : (1 : F) + 1 = 0 + 1 := by simpa [one_add_one_eq_two] using one
      exact one_ne_zero (add_right_cancel h)
  have existsOne : ∃ j, a j = 1 := by
    by_contra absent
    push Not at absent
    have allZero (i : I) : a i = 0 := (singleBit i).resolve_right (absent i)
    simp only [allZero, Finset.sum_const_zero, zero_ne_one] at atOne
  obtain ⟨j, jOne⟩ := existsOne
  refine ⟨j, fun x => ?_⟩
  have otherZero (i : I) (hi : i ≠ j) : a i = 0 :=
    (singleBit i).resolve_right fun h => atMostOne i j hi h jOne
  calc
    (∑ i, if x i then a i else 0) = ∑ i, if i = j then (if x i then a i else 0) else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i = j
      · simp [hi]
      · simp [hi, otherZero i hi]
    _ = if x j then 1 else 0 := by simp [jOne]

end PEqualNP.Research.ClockPhaseProjection

#print axioms PEqualNP.Research.ClockPhaseProjection.booleanLinearProjection
