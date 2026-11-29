import ClippedAlphabet

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

/-- The test at the least alphabet value is always enabled, including when the
unrounded operand lies below that value. Every higher test uses an ordinary comparison. -/
theorem table_roundDown_correct (A : Alphabet m) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (y z : ℝ) (t : Fin m) :
    (∃ i j : Fin (m + 1), (i = 0 ∨ A.value i ≤ y) ∧ (j = 0 ∨ A.value j ≤ z) ∧
      A.value t.succ ≤ f (A.value i, A.value j)) ↔
      A.value t.succ ≤ A.roundDown (f (A.roundDown y, A.roundDown z)) := by
  have output_test := level_le_roundDown_iff A (f (A.roundDown y, A.roundDown z)) t.succ
  constructor
  · rintro ⟨i, j, left, right, value⟩
    have left_le := (level_le_roundDown_iff A y i).2 left
    have right_le := (level_le_roundDown_iff A z j).2 right
    exact output_test.2 (Or.inr (value.trans (mono ⟨left_le, right_le⟩)))
  · intro passed
    obtain ⟨i, left_eq⟩ := roundDown_mem A y
    obtain ⟨j, right_eq⟩ := roundDown_mem A z
    have value := (output_test.1 passed).resolve_left t.succ_ne_zero
    refine ⟨i, j, (level_le_roundDown_iff A y i).1 left_eq.le,
      (level_le_roundDown_iff A z j).1 right_eq.le, ?_⟩
    simpa only [left_eq, right_eq] using value

/-- Clipping limits the distance to an in-range true value. A Lipschitz bound for
the nonlinear gate then propagates the larger of the two input errors. -/
theorem binary_rounding_error (A : Alphabet m) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (spacing : ∀ i : Fin m, A.delta i ≤ δ) (f : ℝ × ℝ → ℝ) (K : ℝ) (KNonneg : 0 ≤ K)
    (lip : ∀ a b : ℝ × ℝ, |f a - f b| ≤ K * max (|a.1 - b.1|) (|a.2 - b.2|))
    (x y u v : ℝ) (hxlo : A.value 0 ≤ u) (hxhi : u ≤ A.value (Fin.last m))
    (hylo : A.value 0 ≤ v) (hyhi : v ≤ A.value (Fin.last m))
    (flo : A.value 0 ≤ f (u, v)) (fhi : f (u, v) ≤ A.value (Fin.last m)) :
    |A.roundDown (f (A.roundDown x, A.roundDown y)) - f (u, v)| ≤
      δ + K * (δ + max (|x - u|) (|y - v|)) := by
  have xerr : |A.roundDown x - u| ≤ δ + |x - u| := by
    simpa only [add_comm] using roundDown_error A δ δNonneg spacing x u hxlo hxhi
  have yerr : |A.roundDown y - v| ≤ δ + |y - v| := by
    simpa only [add_comm] using roundDown_error A δ δNonneg spacing y v hylo hyhi
  have pairError : max (|A.roundDown x - u|) (|A.roundDown y - v|) ≤
      δ + max (|x - u|) (|y - v|) :=
    max_le (xerr.trans (add_le_add le_rfl (le_max_left _ _)))
      (yerr.trans (add_le_add le_rfl (le_max_right _ _)))
  have gateError : |f (A.roundDown x, A.roundDown y) - f (u, v)| ≤
      K * (δ + max (|x - u|) (|y - v|)) :=
    (lip (A.roundDown x, A.roundDown y) (u, v)).trans
      (mul_le_mul_of_nonneg_left pairError KNonneg)
  calc
    _ ≤ |f (A.roundDown x, A.roundDown y) - f (u, v)| + δ :=
      roundDown_error A δ δNonneg spacing (f (A.roundDown x, A.roundDown y)) (f (u, v)) flo fhi
    _ ≤ K * (δ + max (|x - u|) (|y - v|)) + δ := add_le_add gateError le_rfl
    _ = _ := add_comm _ _

end PEqualNP.ResolutionCover.LevelCircuits
