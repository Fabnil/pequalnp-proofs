import RoundedMonotoneAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

private theorem roundDown_bounds (A : Alphabet (m + 1)) (zero : A.value 0 = 0) (y : ℝ)
    (nonnegative : 0 ≤ y) : 0 ≤ A.roundDown y ∧ A.roundDown y ≤ y := by
  have floor_nonneg : 0 ≤ A.roundDown y := by
    simpa only [zero, Alphabet.roundDown] using A.strict.monotone (Fin.zero_le (A.floorRank y))
  have allowed := (level_le_roundDown_iff A y (A.floorRank y)).mp le_rfl
  refine ⟨floor_nonneg, ?_⟩
  rcases allowed with first | below
  · simpa only [Alphabet.roundDown, first, zero] using nonnegative
  · exact below

/-- On a geometric mesh, rounding down on the positive interval loses at
most one ratio step. The zero input is represented exactly. -/
theorem relative_roundDown (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (y : ℝ) (upper : y ≤ A.value (Fin.last (m + 1)))
    (range : y = 0 ∨ A.value (0 : Fin (m + 1)).succ ≤ y) :
    0 ≤ A.roundDown y ∧ A.roundDown y ≤ y ∧ y ≤ R * A.roundDown y := by
  let p : Fin ((m + 1) + 1) := (0 : Fin (m + 1)).succ
  have p_nonneg : 0 ≤ A.value p := by
    simpa only [zero] using A.strict.monotone (Fin.zero_le p)
  have y_nonneg : 0 ≤ y := by
    rcases range with eq | lower
    · simp [eq]
    · exact p_nonneg.trans lower
  obtain ⟨floor_nonneg, floor_le⟩ := roundDown_bounds A zero y y_nonneg
  refine ⟨floor_nonneg, floor_le, ?_⟩
  rcases range with eq | lower
  · exact eq.le.trans (mul_nonneg (zero_le_one.trans ratio) floor_nonneg)
  by_cases last : A.floorRank y = Fin.last (m + 1)
  · have y_le_floor : y ≤ A.roundDown y := by
      simpa only [Alphabet.roundDown, last] using upper
    exact y_le_floor.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio floor_nonneg)
  let j : Fin (m + 1) := ⟨(A.floorRank y).val, Fin.val_lt_last last⟩
  have base : j.castSucc = A.floorRank y := Fin.ext rfl
  have p_le : p ≤ A.floorRank y := by
    have le_value : A.value p ≤ A.value (A.floorRank y) :=
      (level_le_roundDown_iff A y p).mpr (Or.inr lower)
    exact A.strict.le_iff_le.mp le_value
  have j_pos : 0 < j.val :=
    (show 0 < p.val from Nat.zero_lt_succ _).trans_le (show p.val ≤ j.val from p_le)
  have below_next : y < A.value j.succ := by
    apply lt_of_not_ge
    intro next_allowed
    have le_value : A.value j.succ ≤ A.value (A.floorRank y) :=
      (level_le_roundDown_iff A y j.succ).mpr (Or.inr next_allowed)
    have le_rank := A.strict.le_iff_le.mp le_value
    rw [← base] at le_rank
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := j))) le_rank
  have step := spacing j j_pos
  rw [base] at step
  exact below_next.le.trans step

/-- Dropping a value below the first positive level incurs at most that
level as an additional additive error. -/
theorem relative_roundDown_with_floor (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (y : ℝ) (upper : y ≤ A.value (Fin.last (m + 1))) (nonnegative : 0 ≤ y) :
    0 ≤ A.roundDown y ∧ A.roundDown y ≤ y ∧
      y ≤ R * A.roundDown y + A.value (0 : Fin (m + 1)).succ := by
  let p : Fin ((m + 1) + 1) := (0 : Fin (m + 1)).succ
  have floor_bounds := roundDown_bounds A zero y nonnegative
  refine ⟨floor_bounds.1, floor_bounds.2, ?_⟩
  change y ≤ R * A.roundDown y + A.value p
  by_cases first : A.value p ≤ y
  · have p_nonneg : 0 ≤ A.value p := by
      simpa only [zero] using A.strict.monotone (Fin.zero_le p)
    have step := (relative_roundDown A R ratio zero spacing y upper (Or.inr first)).2.2
    exact step.trans (le_add_of_nonneg_right p_nonneg)
  · have gain_nonneg := mul_nonneg (zero_le_one.trans ratio) floor_bounds.1
    exact (le_of_not_ge first).trans (le_add_of_nonneg_left gain_nonneg)

end PEqualNP.ResolutionCover.LevelCircuits
