import Mathlib

open scoped BigOperators

namespace StructuredSignRepair

theorem positive_level_antichain {I : Type*} [DecidableEq I]
    (w : I → ℝ) (positive : ∀ i, 0 < w i) (c : ℝ) :
    IsAntichain (· ⊆ ·) {S : Finset I | (∑ i ∈ S, w i) = c} := by
  intro S hS T hT hne sub
  change (∑ i ∈ S, w i) = c at hS
  change (∑ i ∈ T, w i) = c at hT
  have hnonempty : (T \ S).Nonempty :=
    Finset.sdiff_nonempty.mpr fun other => hne (Finset.Subset.antisymm sub other)
  have hpos := Finset.sum_pos (fun i _ => positive i) hnonempty
  have hsplit := Finset.sum_sdiff (f := w) sub
  linarith

theorem positive_level_card {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (positive : ∀ i, 0 < w i) (c : ℝ) [DecidablePred fun S : Finset I => (∑ i ∈ S, w i) = c] :
    (Finset.univ.filter fun S : Finset I => (∑ i ∈ S, w i) = c).card ≤
      (Fintype.card I).choose (Fintype.card I / 2) := by
  apply IsAntichain.sperner
  exact (positive_level_antichain w positive c).subset
    (fun _ h => (Finset.mem_filter.mp h).2)

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Mixing the target slack witness with a Boolean baseline and a
small correction yields admissible independent flip probabilities. -/
theorem mixture_flip_bounds (b : Bool) {a β ε v u : ℝ}
    (ha : 0 ≤ a) (ha_one : a ≤ 1) (hβ : 0 ≤ β) (hε : 2 * ε ≤ a)
    (hv : β ≤ v ∧ v ≤ 1 - β) (hu : |u| ≤ ε * β) :
    let p := |(1 - a) * bit b + a * v + (1 - a) * u - bit b|
    a * β / 2 ≤ p ∧ p ≤ a := by
  have hsize : ε * β ≤ a * β / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hε hβ]
  have habs : |(1 - a) * u| ≤ a * β / 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha_one)]
    calc
      (1 - a) * |u| ≤ |u| := by nlinarith [mul_nonneg ha (abs_nonneg u)]
      _ ≤ _ := hu.trans hsize
  obtain ⟨hu_min, hu_max⟩ := abs_le.mp habs
  have hlow := mul_le_mul_of_nonneg_left hv.1 ha
  have hhigh := mul_le_mul_of_nonneg_left hv.2 ha
  have hzero : 0 ≤ a * β := mul_nonneg ha hβ
  cases b
  · simp only [bit, Bool.false_eq_true, ite_false, mul_zero, zero_add, sub_zero]
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · simp only [bit, ite_true, mul_one]
    rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith

end StructuredSignRepair
