import OrderedShiftEnvelope

namespace PEqualNP.Research.OrderedShiftRankDefect

open OrderedShiftEnvelope

private theorem prefix_minimum_sub (height : ℕ → ℤ) (shift : ℤ) (finish : ℕ) :
    prefixMinimum (fun j => height j - shift) finish = prefixMinimum height finish - shift := by
  induction finish with
  | zero => rfl
  | succ j ih => simp only [prefixMinimum, ih, min_sub_sub_right]

private theorem prefix_maximum_sub (height : ℕ → ℤ) (shift : ℤ) (finish : ℕ) :
    prefixMaximum (fun j => height j - shift) finish = prefixMaximum height finish - shift := by
  induction finish with
  | zero => rfl
  | succ j ih => simp only [prefixMaximum, ih, max_sub_sub_right]

/-- For a reindexed suffix, the terminal state is obtained by shifting the
input and clipping it between the two translated suffix extrema. -/
theorem terminal_clip_from_height (height shifted : ℕ → ℤ) (width : ℤ) (finish : ℕ)
    (startLower : 0 ≤ shifted 0) (startUpper : shifted 0 ≤ width)
    (step : ∀ j, shifted (j + 1) = clip (height 0 - height (j + 1))
      (width + height 0 - height (j + 1)) (shifted j))
    (overlap : prefixMaximum height finish - prefixMinimum height finish ≤ width) :
    shifted finish + (height finish - height 0) =
      clip (height finish - prefixMinimum height finish) (width + height finish - prefixMaximum height finish)
        (shifted 0 + (height finish - height 0)) := by
  let relative := fun j => height j - height 0
  have origin : relative 0 = 0 := by simp [relative]
  have relativeStep (j : ℕ) : shifted (j + 1) =
      clip (-relative (j + 1)) (width - relative (j + 1)) (shifted j) := by
    rw [step j]
    have lower : height 0 - height (j + 1) = -relative (j + 1) := by dsimp [relative]; omega
    have upper : width + height 0 - height (j + 1) = width - relative (j + 1) := by
      dsimp [relative]
      omega
    rw [lower, upper]
  have relMin : prefixMinimum relative finish = prefixMinimum height finish - height 0 :=
    prefix_minimum_sub height (height 0) finish
  have relMax : prefixMaximum relative finish = prefixMaximum height finish - height 0 :=
    prefix_maximum_sub height (height 0) finish
  have relOverlap : prefixMaximum relative finish - prefixMinimum relative finish ≤ width := by
    rw [relMin, relMax]
    omega
  rw [shifted_eq_prefix_clip relative shifted width finish origin startLower startUpper relativeStep relOverlap,
    relMin, relMax]
  have lower : -(prefixMinimum height finish - height 0) + (height finish - height 0) =
      height finish - prefixMinimum height finish := by omega
  have upper : width - (prefixMaximum height finish - height 0) + (height finish - height 0) =
      width + height finish - prefixMaximum height finish := by omega
  simp only [clip, ← min_add_add_right, ← max_add_add_right, lower, upper]

/-- The last occurrence of a height suffices to detect whether it occurs in
any given suffix. The bottom value represents a height that never occurs. -/
theorem suffix_has_height_iff_last_ge (height : ℕ → ℤ) (first finish : ℕ) (value : ℤ) :
    (∃ j, first ≤ j ∧ j ≤ finish ∧ height j = value) ↔
      (first : WithBot ℕ) ≤ ((Finset.range (finish + 1)).filter fun j => height j = value).max := by
  let occurrences := (Finset.range (finish + 1)).filter fun j => height j = value
  change _ ↔ (first : WithBot ℕ) ≤ occurrences.max
  constructor
  · rintro ⟨j, after, before, equal⟩
    have member : j ∈ occurrences :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), equal⟩
    exact (WithBot.coe_le_coe.mpr after).trans (Finset.le_max member)
  · intro above
    have nonempty : occurrences.Nonempty := by
      by_contra missing
      rw [Finset.not_nonempty_iff_eq_empty.mp missing, Finset.max_empty] at above
      simp at above
    obtain ⟨j, maxEq⟩ := Finset.max_of_nonempty nonempty
    have member := Finset.mem_filter.mp (Finset.mem_of_max maxEq)
    exact ⟨j, WithBot.coe_le_coe.mp (above.trans maxEq.le),
      Nat.lt_succ_iff.mp (Finset.mem_range.mp member.1), member.2⟩

end PEqualNP.Research.OrderedShiftRankDefect

#print axioms PEqualNP.Research.OrderedShiftRankDefect.terminal_clip_from_height
#print axioms PEqualNP.Research.OrderedShiftRankDefect.suffix_has_height_iff_last_ge
