import MonotoneAffineGateBounds

namespace PEqualNP.ResolutionCover.LevelCircuits

open PEqualNP.ResolutionCover.MonotoneReal (bitValue)
open scoped BigOperators

structure Alphabet (m : ℕ) where
  value : Fin (m+1) → ℝ
  strict : StrictMono value

variable {m : ℕ}

noncomputable def Alphabet.delta (A : Alphabet m) (i : Fin m) : ℝ :=
  A.value i.succ - A.value i.castSucc

theorem delta_nonneg (A : Alphabet m) (i : Fin m) : 0 ≤ A.delta i :=
  sub_nonneg.mpr (A.strict (Fin.castSucc_lt_succ (i := i))).le

private theorem threshold_term_succ (A : Alphabet m) (i j : Fin m) :
    A.delta j * bitValue (decide (A.value j.succ ≤ A.value i.succ)) =
      A.delta j * bitValue (decide (A.value j.succ ≤ A.value i.castSucc)) +
        (if j = i then A.delta j else 0) := by
  by_cases same : j = i
  · subst j
    have above : ¬ A.value i.succ ≤ A.value i.castSucc :=
      not_le_of_gt (A.strict (Fin.castSucc_lt_succ (i := i)))
    simp [bitValue, above]
  · have unchanged : A.value j.succ ≤ A.value i.succ ↔ A.value j.succ ≤ A.value i.castSucc := by
      have different : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      simp only [A.strict.le_iff_le, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega
    simp [unchanged, same]

/-- The sum of adjacent increments up through a level is its offset from the first level. -/
theorem reconstruct_level (A : Alphabet m) (i : Fin (m+1)) :
    A.value 0 + (∑ j : Fin m, A.delta j * bitValue (decide (A.value j.succ ≤ A.value i))) =
      A.value i := by
  induction i using Fin.induction with
  | zero =>
    have above (j : Fin m) : ¬ A.value j.succ ≤ A.value 0 :=
      not_le_of_gt (A.strict (show (0 : Fin (m+1)) < j.succ from Nat.zero_lt_succ j.val))
    simp [bitValue, above]
  | succ i ih =>
    simp_rw [threshold_term_succ A i]
    rw [Finset.sum_add_distrib]
    have increment : (∑ j : Fin m, if j = i then A.delta j else 0) = A.delta i := by simp
    rw [increment, ← add_assoc, ih]
    unfold Alphabet.delta
    ring

/-- A monotone binary gate reaches a threshold exactly when a table entry below the
two input levels reaches it. -/
theorem table_level_correct (A : Alphabet m) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (i j : Fin (m+1)) (θ : ℝ) :
    (∃ a b : Fin (m+1), A.value a ≤ A.value i ∧ A.value b ≤ A.value j ∧
      θ ≤ f (A.value a, A.value b)) ↔ θ ≤ f (A.value i, A.value j) := by
  constructor
  · rintro ⟨a, b, leA, leB, threshold⟩
    exact threshold.trans (mono ⟨leA, leB⟩)
  · intro threshold
    exact ⟨i, j, le_rfl, le_rfl, threshold⟩

end PEqualNP.ResolutionCover.LevelCircuits
