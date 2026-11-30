import EndpointCappedBalancedOptimizer

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open PerfectCover (Triple perfectCNF)
open Polytope (matchingPolytope matching_total point weightedScore)
open scoped BigOperators

/-- Binary costs with exactly half the rows costing one on an even board. -/
def BalancedBinaryCost (B : Finset Triple) (x : ↥B → ℝ) : Prop :=
  (∀ t, x t = 0 ∨ x t = 1) ∧ (∑ t, x t) = ((B.card / 2 : ℕ) : ℝ)

theorem balancedInput_complement_iff {B : Finset Triple} (even : Even B.card)
    (x : ↥B → ℝ) : BalancedInput B (fun i => 2 - x i) ↔ BalancedBinaryCost B x := by
  have half : B.card = B.card / 2 + B.card / 2 := by
    obtain ⟨k, hk⟩ := even
    omega
  have size : (B.card : ℝ) = (B.card / 2 : ℕ) + (B.card / 2 : ℕ) := by
    exact_mod_cast half
  have total : (∑ i : ↥B, (2 - x i)) = 2 * (B.card : ℝ) - (∑ i, x i) := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
  constructor
  · rintro ⟨bits, sum⟩
    refine ⟨fun i => ?_, ?_⟩
    · rcases bits i with one | two
      · right
        linarith
      · left
        linarith
    · rw [total, Nat.cast_add] at sum
      linarith
  · rintro ⟨bits, sum⟩
    refine ⟨fun i => ?_, ?_⟩
    · rcases bits i with zero | one
      · right
        linarith
      · left
        linarith
    · rw [total, Nat.cast_add]
      linarith

private theorem cover_total {B : Finset Triple} {flags : ↥B → Bool}
    (cover : Satisfies flags (perfectCNF B)) :
    weightedScore (fun _ => 1) (point flags) = ((B.image (fun t => t 0)).card : ℝ) := by
  apply matching_total B
  exact subset_convexHull ℝ _ ⟨flags, cover, rfl⟩

theorem weightedScore_binary_complement {B : Finset Triple} (x : ↥B → ℝ)
    {flags : ↥B → Bool} (cover : Satisfies flags (perfectCNF B)) :
    weightedScore (fun i => 2 - x i) (point flags) =
      2 * ((B.image (fun t => t 0)).card : ℝ) - weightedScore x (point flags) := by
  have total := cover_total cover
  simp only [weightedScore, one_mul] at total
  simp only [weightedScore, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, total]

theorem weightedScore_le_cover_size {B : Finset Triple} (x : ↥B → ℝ)
    (unit : ∀ i, x i ≤ 1) {flags : ↥B → Bool} (cover : Satisfies flags (perfectCNF B)) :
    weightedScore x (point flags) ≤ ((B.image (fun t => t 0)).card : ℝ) := by
  rw [← cover_total cover]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (unit i) (by cases h : flags i <;> simp [point, h])

/-- The minimum cost is attained by a cover and is a lower bound for every cover. -/
def ExactBalancedCost (B : Finset Triple) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ x, BalancedBinaryCost B x →
    (∀ flags, Satisfies flags (perfectCNF B) → F x ≤ weightedScore x (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ F x = weightedScore x (point flags)

theorem exactBalancedCost_le_cover_size {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactBalancedCost B F) {x : ↥B → ℝ} (costs : BalancedBinaryCost B x) :
    F x ≤ ((B.image (fun t => t 0)).card : ℝ) := by
  obtain ⟨_, flags, cover, value⟩ := exactness x costs
  rw [value]
  apply weightedScore_le_cover_size x _ cover
  intro i
  rcases costs.1 i with h | h <;> norm_num [h]

theorem exactBalancedCost_iff_approximatesBalanced_complement {B : Finset Triple}
    (even : Even B.card) (F : (↥B → ℝ) → ℝ) :
    ExactBalancedCost B F ↔ ApproximatesBalanced B
      (fun w => 2 * ((B.image (fun t => t 0)).card : ℝ) - F (fun i => 2 - w i)) 0 := by
  constructor
  · intro exactness w legal
    let x : ↥B → ℝ := fun i => 2 - w i
    have double : (fun i => 2 - x i) = w := by
      ext i
      dsimp [x]
      ring
    have balanced := (balancedInput_complement_iff even x).mp (double ▸ legal)
    obtain ⟨lower, flags, cover, value⟩ := exactness x balanced
    refine ⟨fun b valid => ?_, flags, cover, ?_⟩
    · have bound := lower b valid
      have score := weightedScore_binary_complement x valid
      rw [double] at score
      change weightedScore w (point b) ≤ _ - F x + 0
      linarith
    · have score := weightedScore_binary_complement x cover
      rw [double] at score
      change _ - F x ≤ weightedScore w (point flags) + 0
      linarith
  · intro exactness x legal
    let w : ↥B → ℝ := fun i => 2 - x i
    have double : (fun i => 2 - w i) = x := by
      ext i
      dsimp [w]
      ring
    have balanced := (balancedInput_complement_iff even x).mpr legal
    obtain ⟨upper, flags, cover, value⟩ := exactness w balanced
    have score := weightedScore_binary_complement x cover
    have bound := upper flags cover
    dsimp only at bound value
    rw [double] at bound value
    refine ⟨fun b valid => ?_, flags, cover, ?_⟩
    · have bounded := upper b valid
      dsimp only at bounded
      rw [double] at bounded
      have other := weightedScore_binary_complement x valid
      change weightedScore w (point b) = _ at other
      linarith
    · change weightedScore w (point flags) = _ at score
      linarith

end PEqualNP.ResolutionCover.RationalSimulation
