import DistanceBase

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

theorem l1Distance_readCoordinates_le {U V : Type} [Fintype U] [Fintype V]
    (tap : U ↪ V) (x y : V → ℝ) :
    l1Distance (readCoordinates tap x) (readCoordinates tap y) ≤ l1Distance x y := by
  calc
    _ = ∑ i ∈ (Finset.univ : Finset U).map tap, |x i - y i| :=
      (Finset.sum_map Finset.univ tap (fun i => |x i - y i|)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

theorem slack_l1_lipschitz {n : Nat} (a : Fin n → Bool) (x y : Pair n → ℝ) :
    |slack a x - slack a y| ≤ l1Distance x y := by
  let tap := Function.Embedding.refl (Pair n)
  let w := ternaryWeight tap a
  have slack_eq (z : Pair n → ℝ) :
      slack a z = weightedScore (fun _ => 1) z + 1 - weightedScore w z := by
    have score := weightedScore_ternaryWeight tap a z
    change weightedScore w z = weightedScore (fun _ => 1) z + 1 - slack a z at score
    linarith
  have difference : slack a x - slack a y = ∑ i, (1 - w i) * (x i - y i) := by
    rw [slack_eq x, slack_eq y]
    simp only [weightedScore, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [difference]
  calc
    _ ≤ ∑ i, |(1 - w i) * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1Distance x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      have values : w i = 0 ∨ w i = 1 ∨ w i = 2 := ternaryWeight_values tap a i
      have coefficient : |1 - w i| ≤ 1 := by
        rcases values with h | h | h <;> norm_num [h]
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) coefficient

theorem weightedScore_submask {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (x : V → ℝ) :
    weightedScore (point (fun i => decide (i ∈ R))) x = ∑ i ∈ R, x i := by
  simp only [weightedScore, point, decide_eq_true_eq, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_univ_mem]

theorem weightedScore_submask_le {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (b : V → Bool) :
    weightedScore (point (fun i => decide (i ∈ R))) (point b) ≤ (R.card : ℝ) := by
  rw [weightedScore_submask]
  calc
    _ ≤ ∑ i ∈ R, (1 : ℝ) := Finset.sum_le_sum fun i _ => by cases h : b i <;> simp [point, h]
    _ = _ := by simp

theorem weightedScore_submask_eq {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (b : V → Bool) (sub : R ⊆ selectedCoordinates b) :
    weightedScore (point (fun i => decide (i ∈ R))) (point b) = (R.card : ℝ) := by
  rw [weightedScore_submask]
  calc
    _ = ∑ i ∈ R, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have chosen : b i = true := by simpa [selectedCoordinates] using sub hi
      simp [point, chosen]
    _ = _ := by simp

end PEqualNP.ResolutionCover.Polytope
