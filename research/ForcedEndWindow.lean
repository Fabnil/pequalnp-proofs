import Mathlib

namespace PEqualNP.Research.ForcedEndWindow

private def clip (lower upper x : ℤ) : ℤ := min upper (max lower x)

private theorem clip_of_inside {l u x : ℤ} (hl : l ≤ x) (hu : x ≤ u) :
    clip l u x = x := by
  simp [clip, max_eq_right hl, min_eq_right hu]

/-- A witness placing each extreme of the full clipping window on one
side of the probe gives the label of every forced probe. The allowed
terminal predicate is unrestricted. -/
theorem forced_probe_from_window_endpoints
    (allowed : ℤ → Prop) (L U preL preU postL postU start probe : ℤ)
    (ordered : L ≤ U) (pre_contains : preL ≤ L ∧ U ≤ preU)
    (post_contains : postL ≤ L ∧ U ≤ postU)
    (lowerOnLeft upperOnLeft : Bool)
    (lower_witness : (if lowerOnLeft then preL else postL) = L)
    (upper_witness : (if upperOnLeft then preU else postU) = U)
    (start_safe : allowed (clip L U start))
    (forced : clip preL preU start = probe ∨ ¬ allowed (clip postL postU probe)) :
    clip preL preU start = probe ↔
      if start < L then
        probe = L ∨ (probe < L ∧ lowerOnLeft = false)
      else if U < start then
        probe = U ∨ (U < probe ∧ upperOnLeft = false)
      else probe = start := by
  have reached_of_safe (h : allowed (clip postL postU probe)) :
      clip preL preU start = probe := forced.resolve_right (by simpa using not_not_intro h)
  by_cases below : start < L
  · simp only [below, ite_true]
    have safeL : allowed L := by
      simpa [clip, max_eq_left below.le, min_eq_right ordered] using start_safe
    have reach_le : clip preL preU start ≤ L :=
      (min_le_right _ _).trans (max_le pre_contains.1 below.le)
    have atL : probe = L → clip preL preU start = probe := by
      intro h
      apply reached_of_safe
      simpa [h, clip_of_inside post_contains.1 (ordered.trans post_contains.2)] using safeL
    cases lowerOnLeft with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at lower_witness
      simp only [and_true]
      refine ⟨fun h => eq_or_lt_of_le (h ▸ reach_le), ?_⟩
      rintro (eq | lt)
      · exact atL eq
      · apply reached_of_safe
        have same : clip postL postU probe = L := by
          rw [lower_witness]
          simp [clip, max_eq_left lt.le, min_eq_right (ordered.trans post_contains.2)]
        exact same.symm ▸ safeL
    | true =>
      simp only [ite_true] at lower_witness
      simp only [Bool.true_eq_false, and_false, or_false]
      have same : clip preL preU start = L := by
        rw [lower_witness]
        simp [clip, max_eq_left below.le, min_eq_right (ordered.trans pre_contains.2)]
      rw [same, eq_comm]
  · by_cases above : U < start
    · simp only [below, above, ite_false, ite_true]
      have safeU : allowed U := by
        have hlo : L ≤ start := ordered.trans above.le
        simpa [clip, max_eq_right hlo, min_eq_left above.le] using start_safe
      have reach_ge : U ≤ clip preL preU start :=
        le_min pre_contains.2 (above.le.trans (le_max_right _ _))
      have atU : probe = U → clip preL preU start = probe := by
        intro h
        apply reached_of_safe
        simpa [h, clip_of_inside (post_contains.1.trans ordered) post_contains.2] using safeU
      cases upperOnLeft with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at upper_witness
        simp only [and_true]
        refine ⟨fun h => (eq_or_lt_of_le (h ▸ reach_ge)).imp Eq.symm id, ?_⟩
        rintro (eq | lt)
        · exact atU eq
        · apply reached_of_safe
          have same : clip postL postU probe = U := by
            rw [upper_witness]
            simp [clip, max_eq_right ((post_contains.1.trans ordered).trans lt.le),
              min_eq_left lt.le]
          exact same.symm ▸ safeU
      | true =>
        simp only [ite_true] at upper_witness
        simp only [Bool.true_eq_false, and_false, or_false]
        have same : clip preL preU start = U := by
          rw [upper_witness]
          simp [clip, max_eq_right ((pre_contains.1.trans ordered).trans above.le),
            min_eq_left above.le]
        rw [same, eq_comm]
    · simp only [below, above, ite_false]
      have hlo := pre_contains.1.trans (le_of_not_gt below)
      have hhi := (le_of_not_gt above).trans pre_contains.2
      rw [clip_of_inside hlo hhi, eq_comm]

end PEqualNP.Research.ForcedEndWindow

#print axioms PEqualNP.Research.ForcedEndWindow.forced_probe_from_window_endpoints
