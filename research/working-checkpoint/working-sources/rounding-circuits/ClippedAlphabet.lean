import BoundedLevelAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

private noncomputable def rankCandidates (A : Alphabet m) (y : ℝ) : Finset (Fin (m+1)) :=
  Finset.univ.filter (fun i => i = 0 ∨ A.value i ≤ y)

private theorem mem_rankCandidates (A : Alphabet m) (y : ℝ) (i : Fin (m+1)) :
    i ∈ rankCandidates A y ↔ i = 0 ∨ A.value i ≤ y := by
  simp [rankCandidates]

private theorem rankCandidates_nonempty (A : Alphabet m) (y : ℝ) :
    (rankCandidates A y).Nonempty :=
  ⟨0, (mem_rankCandidates A y 0).mpr (Or.inl rfl)⟩

/-- The largest index below the argument, with the first index available as a floor. -/
noncomputable def Alphabet.floorRank (A : Alphabet m) (y : ℝ) : Fin (m+1) :=
  (rankCandidates A y).max' (rankCandidates_nonempty A y)

noncomputable def Alphabet.roundDown (A : Alphabet m) (y : ℝ) : ℝ :=
  A.value (A.floorRank y)

theorem roundDown_mem (A : Alphabet m) (y : ℝ) : A.roundDown y ∈ Set.range A.value :=
  ⟨A.floorRank y, rfl⟩

private theorem floorRank_allowed (A : Alphabet m) (y : ℝ) :
    A.floorRank y = 0 ∨ A.value (A.floorRank y) ≤ y :=
  (mem_rankCandidates A y _).mp (Finset.max'_mem _ _)

private theorem rank_le_floorRank (A : Alphabet m) (y : ℝ) (i : Fin (m+1))
    (allowed : i = 0 ∨ A.value i ≤ y) : i ≤ A.floorRank y :=
  Finset.le_max' (rankCandidates A y) i ((mem_rankCandidates A y i).mpr allowed)

theorem level_le_roundDown_iff (A : Alphabet m) (y : ℝ) (i : Fin (m+1)) :
    A.value i ≤ A.roundDown y ↔ i = 0 ∨ A.value i ≤ y := by
  constructor
  · intro leRound
    rcases floorRank_allowed A y with first | allowed
    · have leRank : i ≤ A.floorRank y := A.strict.le_iff_le.mp leRound
      rw [first] at leRank
      exact Or.inl (le_antisymm leRank (Fin.zero_le _))
    · exact Or.inr (leRound.trans allowed)
  · intro allowed
    exact A.strict.monotone (rank_le_floorRank A y i allowed)

/-- Clipping to the alphabet and rounding down adds at most one level spacing to
the error relative to a point in the alphabet's interval. -/
theorem roundDown_error (A : Alphabet m) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (spacing : ∀ t : Fin m, A.delta t ≤ δ) (y u : ℝ)
    (lower : A.value 0 ≤ u) (upper : u ≤ A.value (Fin.last m)) :
    |A.roundDown y - u| ≤ |y-u| + δ := by
  by_cases below : y < A.value 0
  · have first : A.floorRank y = 0 := by
      rcases floorRank_allowed A y with first | allowed
      · exact first
      · have lowValue := A.strict.monotone (Fin.zero_le (A.floorRank y))
        exact ((not_le_of_gt below) (lowValue.trans allowed)).elim
    rw [Alphabet.roundDown, first, abs_of_nonpos (sub_nonpos.mpr lower),
      abs_of_nonpos (sub_nonpos.mpr (below.le.trans lower))]
    linarith only [below, δNonneg]
  by_cases high : A.value (Fin.last m) ≤ y
  · have last : A.floorRank y = Fin.last m :=
      le_antisymm (Fin.le_last _) (rank_le_floorRank A y _ (Or.inr high))
    rw [Alphabet.roundDown, last, abs_of_nonneg (sub_nonneg.mpr upper),
      abs_of_nonneg (sub_nonneg.mpr (upper.trans high))]
    linarith only [high, δNonneg]
  have rounded_le : A.roundDown y ≤ y := by
    rcases floorRank_allowed A y with first | allowed
    · simpa only [Alphabet.roundDown, first] using le_of_not_gt below
    · exact allowed
  have notLast : A.floorRank y ≠ Fin.last m := by
    intro last
    exact high (by simpa only [Alphabet.roundDown, last] using rounded_le)
  let r : Fin m := ⟨(A.floorRank y).val, Fin.val_lt_last notLast⟩
  have base : r.castSucc = A.floorRank y := Fin.ext rfl
  have next : y < A.value r.succ := by
    apply lt_of_not_ge
    intro allowed
    have leRank := rank_le_floorRank A y r.succ (Or.inr allowed)
    rw [← base] at leRank
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := r))) leRank
  have discretization : |A.roundDown y-y| ≤ δ := by
    have gap := spacing r
    change A.value r.succ - A.value r.castSucc ≤ δ at gap
    rw [base] at gap
    change A.value r.succ - A.roundDown y ≤ δ at gap
    rw [abs_of_nonpos (sub_nonpos.mpr rounded_le)]
    linarith only [gap, next]
  calc
    _ ≤ |A.roundDown y-y| + |y-u| := abs_sub_le (A.roundDown y) y u
    _ ≤ _ := by linarith only [discretization]

end PEqualNP.ResolutionCover.LevelCircuits
