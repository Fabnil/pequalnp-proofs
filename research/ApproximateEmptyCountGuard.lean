import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ApproximateEmptyCountGuard

private def ideal (scale : ℝ) (empty : Bool) : ℝ :=
  if empty then scale else 0

/-- Summing signed local terms approximates the scaled number of empty rows.
The finite gap persists after rounding the public comparison offset. -/
theorem rounded_count_guard {ι : Type*} (rows : Finset ι) (empty : ι → Bool)
    (scores : ι → ℤ) (scale : ℝ) (hscale : 4 ≤ scale)
    (herr : (∑ i ∈ rows, |(scores i : ℝ) - (if empty i then scale else 0)|) ≤ 3 * scale / 16) :
    (0 < ⌊scale / 2⌋ - ∑ i ∈ rows, scores i) ↔
      ∀ i ∈ rows, empty i = false := by
  change (∑ i ∈ rows, |(scores i : ℝ) - ideal scale (empty i)|) ≤ 3 * scale / 16 at herr
  have hnonneg : 0 ≤ scale := by linarith
  have habs : |(∑ i ∈ rows, (scores i : ℝ)) - ∑ i ∈ rows, ideal scale (empty i)| ≤
      3 * scale / 16 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans herr
  have hs := abs_le.mp habs
  have hfloor₁ : (⌊scale / 2⌋ : ℝ) ≤ scale / 2 := Int.floor_le _
  have hfloor₂ : scale / 2 < (⌊scale / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · intro hpos i hi
    cases hb : empty i with
    | false => rfl
    | true =>
      exfalso
      have hideal : scale ≤ ∑ j ∈ rows, ideal scale (empty j) := by
        calc
          scale = ideal scale (empty i) := by simp [ideal, hb]
          _ ≤ ∑ j ∈ rows, ideal scale (empty j) := by
            apply Finset.single_le_sum _ hi
            intro j _
            cases empty j <;> simp [ideal, hnonneg]
      have hreal : (∑ j ∈ rows, (scores j : ℝ)) < (⌊scale / 2⌋ : ℝ) := by
        exact_mod_cast sub_pos.mp hpos
      linarith [hs.1]
  · intro hall
    have hideal : (∑ i ∈ rows, ideal scale (empty i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [ideal, hall i hi]
    have hreal : (∑ i ∈ rows, (scores i : ℝ)) < (⌊scale / 2⌋ : ℝ) := by
      rw [hideal, sub_zero] at hs
      linarith [hs.2]
    apply sub_pos.mpr
    exact_mod_cast hreal

/-- The second integer comparison accepts exactly the complement. -/
theorem complementary_comparison (score : ℤ) : (0 < 1 - score) ↔ ¬ 0 < score := by
  omega

end PEqualNP.Research.ApproximateEmptyCountGuard

#print axioms PEqualNP.Research.ApproximateEmptyCountGuard.rounded_count_guard
#print axioms PEqualNP.Research.ApproximateEmptyCountGuard.complementary_comparison
