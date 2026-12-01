import CriticalRankCut
import Mathlib.Data.Finset.Max

namespace PEqualNP.ResolutionCover.SliceComparator

/-- Encode a Boolean label by the signs used in an integer correlation sum. -/
def thresholdLabelSign {α : Type*} (label : α → Bool) (x : α) : ℤ :=
  if label x then 1 else -1

private theorem thresholdPointMargin (bit : Bool) {a h : ℕ}
    (test : bit = true ↔ h ≤ a) :
    (1 : ℤ) ≤ (if bit then 1 else -1) * (2 * (a : ℤ) - 2 * (h : ℤ) + 1) := by
  cases bit with
  | false =>
      have below : ¬ h ≤ a := fun yes => Bool.false_ne_true (test.mpr yes)
      simp
      omega
  | true =>
      have above := test.mp rfl
      simp
      omega

/-- A weighted threshold for balanced labels has a positively correlated tap. -/
theorem exists_weightedThresholdTap_correlation {α ι : Type*}
    [Fintype α] [Nonempty α] [Fintype ι]
    (label : α → Bool) (weights : ι → ℕ) (taps : ι → α → Bool) (h : ℕ)
    (balanced : ∑ x, thresholdLabelSign label x = 0)
    (threshold : ∀ x, label x = true ↔ h ≤ ∑ j, weights j * (taps j x).toNat) :
    ∃ j, 0 < weights j ∧
      (Fintype.card α : ℤ) ≤ 2 * ((∑ k, weights k : ℕ) : ℤ) *
        (∑ x, thresholdLabelSign label x * ((taps j x).toNat : ℤ)) := by
  classical
  let y := thresholdLabelSign label
  let A (x : α) : ℤ := ∑ j, (weights j : ℤ) * ((taps j x).toNat : ℤ)
  let corr (j : ι) : ℤ := ∑ x, y x * ((taps j x).toNat : ℤ)
  have point (x : α) : 1 ≤ y x * (2 * A x - 2 * (h : ℤ) + 1) := by
    simpa [y, A, thresholdLabelSign] using thresholdPointMargin (label x) (threshold x)
  have sumMargin : (Fintype.card α : ℤ) ≤ ∑ x, y x * (2 * A x - 2 * (h : ℤ) + 1) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have balance : ∑ x, y x = 0 := balanced
  have cancel :
      (∑ x, y x * (2 * A x - 2 * (h : ℤ) + 1)) = 2 * (∑ x, y x * A x) := by
    calc
      _ = ∑ x, (2 * (y x * A x) + (1 - 2 * (h : ℤ)) * y x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, balance, mul_zero, add_zero]
  have factor : (∑ x, y x * A x) = ∑ j, (weights j : ℤ) * corr j := by
    calc
      _ = ∑ x, ∑ j, (weights j : ℤ) * (y x * ((taps j x).toNat : ℤ)) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [A, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j, ∑ x, (weights j : ℤ) * (y x * ((taps j x).toNat : ℤ)) :=
        Finset.sum_comm
      _ = _ := by simp only [corr, Finset.mul_sum]
  rw [cancel, factor] at sumMargin
  let live : Finset ι := Finset.univ.filter (fun j => 0 < weights j)
  have mem_live (j : ι) : j ∈ live ↔ 0 < weights j := by simp [live]
  have liveNonempty : live.Nonempty := by
    by_contra empty
    have zero (j : ι) : weights j = 0 := by
      by_contra nonzero
      exact empty ⟨j, (mem_live j).mpr (Nat.pos_of_ne_zero nonzero)⟩
    simp only [zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero] at sumMargin
    have positive : 0 < Fintype.card α := Fintype.card_pos
    omega
  obtain ⟨j, member, largest⟩ := live.exists_max_image corr liveNonempty
  refine ⟨j, (mem_live j).mp member, ?_⟩
  have weightedMax : (∑ k, (weights k : ℤ) * corr k) ≤ ∑ k, (weights k : ℤ) * corr j := by
    apply Finset.sum_le_sum
    intro k _
    by_cases active : 0 < weights k
    · exact mul_le_mul_of_nonneg_left (largest k ((mem_live k).mpr active)) (by positivity)
    · have zero : weights k = 0 := by omega
      simp [zero]
  calc
    (Fintype.card α : ℤ) ≤ 2 * (∑ k, (weights k : ℤ) * corr k) := sumMargin
    _ ≤ 2 * (∑ k, (weights k : ℤ) * corr j) :=
      mul_le_mul_of_nonneg_left weightedMax (by decide)
    _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum, mul_assoc]

/-- At a positive even probe where the target is true, the cut reads a single rank threshold. -/
theorem criticalCutOfRank_sub_one_even_threshold {n w : ℕ} {f : (Fin n → Bool) → Bool}
    (A : (Fin n → Bool) → ℕ) (X : Fin n → Bool)
    (weight : hammingWeight X = w) (positive : 0 < w) (even : w % 2 = 0)
    (yes : f X = true) :
    criticalCutOfRank f (fun Y => A Y - 1) X = decide (w / 2 + 1 ≤ A X) := by
  apply Bool.eq_iff_iff.mpr
  simp only [criticalCutOfRank, weight, yes, Bool.toNat_true, decide_eq_true_eq]
  omega

end PEqualNP.ResolutionCover.SliceComparator
