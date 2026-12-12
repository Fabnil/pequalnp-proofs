import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.SignedInteractions

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The additive part of a table score. -/
def additiveScore (bias : ℝ) (a : ι → A → ℝ) (x : ι → A) : ℝ :=
  bias + ∑ i, a i (x i)

theorem additiveScore_update (bias : ℝ) (a : ι → A → ℝ)
    (x : ι → A) (i : ι) (v : A) :
    additiveScore bias a (Function.update x i v)
      = additiveScore bias a x + a i v - a i (x i) := by
  have hsum :
      (∑ j, a j (Function.update x i v j))
        = ∑ j, Function.update (fun j => a j (x j)) i (a i v) j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  unfold additiveScore
  rw [hsum, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have hx := Finset.sum_erase_add Finset.univ (fun j => a j (x j)) (Finset.mem_univ i)
  linarith

/-- Soundness on an erased row forces an additive deficit after accounting for the interaction. -/
theorem erase_forces_row_deficit (bias : ℝ) (a : ι → A → ℝ) (g : (ι → A) → ℝ)
    (anchor : ι → A) (i : ι) (empty : A) (M : ℝ)
    (hM : a i (anchor i) ≤ M)
    (hsound : additiveScore bias a (Function.update anchor i empty)
        + g (Function.update anchor i empty) ≤ 0) :
    additiveScore bias a anchor + g anchor
      - (g anchor - g (Function.update anchor i empty)) ≤ M - a i empty := by
  rw [additiveScore_update] at hsound
  linarith

omit [DecidableEq ι] in
/-- Accepting tables below an interaction cap have bounded sum of clipped local deficits. -/
theorem accept_forces_small_clipped_sum (bias : ℝ) (a : ι → A → ℝ)
    (g : (ι → A) → ℝ) (M : ι → ℝ) (x : ι → A) (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < w i) (hM : ∀ i, a i (x i) ≤ M i)
    (K : ℝ) (hg : g x ≤ K) (haccept : 0 < additiveScore bias a x + g x) :
    (∑ i ∈ I, w i * min ((M i - a i (x i)) / w i) 1)
      < bias + (∑ i, M i) + K := by
  have hclip :
      (∑ i ∈ I, w i * min ((M i - a i (x i)) / w i) 1)
        ≤ ∑ i ∈ I, (M i - a i (x i)) := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ w i * ((M i - a i (x i)) / w i) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi).le
      _ = _ := by field_simp [ne_of_gt (hw i hi)]
  have hfull : (∑ i ∈ I, (M i - a i (x i))) ≤ ∑ i, (M i - a i (x i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => sub_nonneg.mpr (hM i))
  apply lt_of_le_of_lt (hclip.trans hfull)
  rw [Finset.sum_sub_distrib]
  unfold additiveScore at haccept
  linarith

/-- The square of one signed row aggregate has this exact canonical anchor residual. -/
theorem canonical_square_residual (z y : ι → A → ℝ) (M : ℝ) (anchor x : ι → A)
    (hzero : (∑ i, y i (anchor i)) = 0) :
    let p (v : ι → A) := 1 - (∑ i, z i (v i)) - M * (∑ i, y i (v i)) ^ 2
    let delta (i : ι) := y i (x i) - y i (anchor i)
    p x - (p anchor + ∑ i, (p (Function.update anchor i (x i)) - p anchor))
      = M * ((∑ i, delta i ^ 2) - (∑ i, delta i) ^ 2) := by
  dsimp only
  have hupdate (a : ι → A → ℝ) (i : ι) :
      (∑ j, a j (Function.update anchor i (x i) j))
        = (∑ j, a j (anchor j)) + a i (x i) - a i (anchor i) := by
    simpa [additiveScore] using additiveScore_update 0 a anchor i (x i)
  simp_rw [hupdate, hzero, zero_add]
  have hterm (i : ι) :
      1 - ((∑ j, z j (anchor j)) + z i (x i) - z i (anchor i))
          - M * (y i (x i) - y i (anchor i)) ^ 2
          - (1 - (∑ j, z j (anchor j)) - M * 0 ^ 2)
        = (z i (anchor i) - z i (x i)) - M * (y i (x i) - y i (anchor i)) ^ 2 := by
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero]
  ring

end PEqualNP.Research.SignedInteractions

#print axioms PEqualNP.Research.SignedInteractions.erase_forces_row_deficit
#print axioms PEqualNP.Research.SignedInteractions.accept_forces_small_clipped_sum
#print axioms PEqualNP.Research.SignedInteractions.canonical_square_residual
