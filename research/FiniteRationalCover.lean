import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PEqualNP.ResolutionCover.SliceComparator.FiniteRationalCover

open scoped BigOperators

def signBit (b : Bool) : ℝ := if b then 1 else -1

def rowLoss {K : ℕ} (p : Fin K → ℝ) (z : Fin K → Bool) : ℝ :=
  ∑ i, (p i - signBit (z i)) ^ 2

def productLoss {J K : ℕ} (p : Fin J → Fin K → ℝ) (z : Fin K → Bool) : ℝ :=
  ∏ j, rowLoss (p j) z

noncomputable def averageLoss {J K : ℕ} (p : Fin J → Fin K → ℝ) : ℝ :=
  (∑ z : Fin K → Bool, productLoss p z) / (2 : ℝ) ^ K

theorem exists_unmatched {J K : ℕ} (code : Fin J → Fin K → Bool) (few : J < 2 ^ K) :
    ∃ z, ∀ j, z ≠ code j := by
  classical
  by_contra! cover
  have onto : Function.Surjective code := by
    intro z
    obtain ⟨j, equal⟩ := cover z
    exact ⟨j, equal.symm⟩
  have enough := Fintype.card_le_of_surjective code onto
  simp at enough
  exact (Nat.not_le_of_gt few) enough

private theorem rowLoss_nonneg {K : ℕ} (p : Fin K → ℝ) (z : Fin K → Bool) :
    0 ≤ rowLoss p z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem productLoss_nonneg {J K : ℕ} (p : Fin J → Fin K → ℝ) (z : Fin K → Bool) :
    0 ≤ productLoss p z :=
  Finset.prod_nonneg fun _ _ => rowLoss_nonneg _ _

/-- With fewer predictions than sign vectors, one vector differs by at least
one in some coordinate from each real prediction row. -/
theorem exists_largeLoss {J K : ℕ} (p : Fin J → Fin K → ℝ) (few : J < 2 ^ K) :
    ∃ z, 1 ≤ productLoss p z := by
  let code (j : Fin J) (i : Fin K) : Bool := decide (0 ≤ p j i)
  obtain ⟨z, missing⟩ := exists_unmatched code few
  refine ⟨z, Finset.one_le_prod₀ ?_⟩
  intro j _
  have diff : ∃ i, z i ≠ code j i := by
    by_contra! equal
    exact missing j (funext equal)
  obtain ⟨i, mismatch⟩ := diff
  change z i ≠ decide (0 ≤ p j i) at mismatch
  have separated : 1 ≤ (p j i - signBit (z i)) ^ 2 := by
    cases hz : z i with
    | false =>
      have ge : 0 ≤ p j i := by
        by_contra! neg
        exact mismatch (by simp [hz, not_le_of_gt neg])
      change 1 ≤ (p j i - (-1)) ^ 2
      nlinarith [sq_nonneg (p j i)]
    | true =>
      have lt : p j i < 0 := by
        by_contra! nonneg
        exact mismatch (by simp [hz, nonneg])
      change 1 ≤ (p j i - 1) ^ 2
      nlinarith [sq_nonneg (p j i)]
  exact separated.trans (Finset.single_le_sum (fun k _ => sq_nonneg (p j k - signBit (z k)))
    (Finset.mem_univ i))

theorem averageLoss_lower {J K : ℕ} (p : Fin J → Fin K → ℝ) (few : J < 2 ^ K) :
    1 / (2 : ℝ) ^ K ≤ averageLoss p := by
  classical
  obtain ⟨z, hz⟩ := exists_largeLoss p few
  exact div_le_div_of_nonneg_right
    (hz.trans (Finset.single_le_sum (fun w _ => productLoss_nonneg p w) (Finset.mem_univ z)))
    (pow_nonneg (by norm_num) K)

private theorem rowLoss_le {K : ℕ} (p : Fin K → ℝ) (z : Fin K → Bool)
    (bounded : ∀ i, |p i| ≤ 1) : rowLoss p z ≤ 4 * (K : ℝ) := by
  have point (i : Fin K) : (p i - signBit (z i)) ^ 2 ≤ 4 := by
    have lower := (abs_le.mp (bounded i)).1
    have upper := (abs_le.mp (bounded i)).2
    have signs : -1 ≤ signBit (z i) ∧ signBit (z i) ≤ 1 := by
      cases z i <;> norm_num [signBit]
    have dist : |p i - signBit (z i)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [signs.2], by linarith [signs.1]⟩
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) dist 2
  calc
    rowLoss p z ≤ (∑ _ : Fin K, (4 : ℝ)) := Finset.sum_le_sum fun i _ => point i
    _ = 4 * (K : ℝ) := by simp [mul_comm]

private theorem rowLoss_le_error {K : ℕ} (p : Fin K → ℝ) (z : Fin K → Bool) (ε : ℝ)
    (accurate : ∀ i, |p i - signBit (z i)| ≤ ε) : rowLoss p z ≤ (K : ℝ) * ε ^ 2 := by
  calc
    rowLoss p z ≤ ∑ _ : Fin K, ε ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (accurate i) 2
    _ = (K : ℝ) * ε ^ 2 := by simp

theorem productLoss_upper {J K : ℕ} (p : Fin J → Fin K → ℝ) (z : Fin K → Bool) (ε : ℝ)
    (bounded : ∀ j i, |p j i| ≤ 1)
    (covered : ∃ j, ∀ i, |p j i - signBit (z i)| ≤ ε) :
    productLoss p z ≤ (K : ℝ) * ε ^ 2 * (4 * (K : ℝ)) ^ (J - 1) := by
  classical
  obtain ⟨j, close⟩ := covered
  have remainder : (∏ k ∈ (Finset.univ.erase j), rowLoss (p k) z) ≤
      (4 * (K : ℝ)) ^ (J - 1) := by
    calc
      _ ≤ ∏ _ ∈ (Finset.univ.erase j), 4 * (K : ℝ) :=
        Finset.prod_le_prod₀ (fun k _ => rowLoss_nonneg (p k) z)
          (fun k _ => rowLoss_le (p k) z (bounded k))
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  unfold productLoss
  rw [← Finset.mul_prod_erase Finset.univ (fun k => rowLoss (p k) z) (Finset.mem_univ j)]
  exact mul_le_mul (rowLoss_le_error (p j) z ε close) remainder
    (Finset.prod_nonneg fun k _ => rowLoss_nonneg (p k) z)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- If a pointwise cover by bounded real predictions has an exact match of the
weighted loss moments with a uniform independent target, its error obeys the
independent-target lower bound. The weights need not be normalized. -/
theorem error_lower_of_equal_moment {J K : ℕ} {X : Type*} [Fintype X]
    (pred : X → Fin J → Fin K → ℝ) (target : X → Fin K → Bool)
    (weight : X → ℝ) (ε : ℝ) (few : J < 2 ^ K)
    (weights_nonneg : ∀ x, 0 ≤ weight x) (total_pos : 0 < ∑ x, weight x)
    (bounded : ∀ x j i, |pred x j i| ≤ 1)
    (covered : ∀ x, ∃ j, ∀ i, |pred x j i - signBit (target x i)| ≤ ε)
    (moment : (∑ x, weight x * productLoss (pred x) (target x)) =
      ∑ x, weight x * averageLoss (pred x)) :
    1 / (2 : ℝ) ^ K ≤ (K : ℝ) * ε ^ 2 * (4 * (K : ℝ)) ^ (J - 1) := by
  apply le_of_mul_le_mul_left _ total_pos
  calc
    (∑ x, weight x) * (1 / (2 : ℝ) ^ K) = ∑ x, weight x * (1 / (2 : ℝ) ^ K) :=
      Finset.sum_mul ..
    _ ≤ ∑ x, weight x * averageLoss (pred x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (averageLoss_lower (pred x) few)
        (weights_nonneg x)
    _ = ∑ x, weight x * productLoss (pred x) (target x) := moment.symm
    _ ≤ ∑ x, weight x * ((K : ℝ) * ε ^ 2 * (4 * (K : ℝ)) ^ (J - 1)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (productLoss_upper (pred x) (target x) ε (bounded x) (covered x)) (weights_nonneg x)
    _ = (∑ x, weight x) * ((K : ℝ) * ε ^ 2 * (4 * (K : ℝ)) ^ (J - 1)) :=
      (Finset.sum_mul ..).symm

end PEqualNP.ResolutionCover.SliceComparator.FiniteRationalCover
