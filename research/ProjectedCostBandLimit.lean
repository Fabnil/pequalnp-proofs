import MinPlusZeroTest
import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.RationalSimulation

open BinaryWeights (enabled)
open MinPlus (zeroCosts)
open Polytope (point weightedScore)
open scoped BigOperators

/-- For a coordinate projection with positive input literals and constants,
the score of a fixed cover can change by at most the width of the allowed
cost-count interval. The all-true and all-false inputs bound every coordinate. -/
theorem projected_cover_score_gap_le_width {U V : Type} [Fintype V] (wires : V → Bool ⊕ U)
    {lower upper : ℝ} (inside : ∀ X, lower ≤ (∑ t, zeroCosts (enabled wires X) t) ∧
      (∑ t, zeroCosts (enabled wires X) t) ≤ upper) (X Y : U → Bool) (flags : V → Bool) :
    weightedScore (zeroCosts (enabled wires Y)) (point flags) ≤
      weightedScore (zeroCosts (enabled wires X)) (point flags) + (upper-lower) := by
  let cost (x : U → Bool) := zeroCosts (enabled wires x)
  let lo : U → Bool := fun _ => true
  let hi : U → Bool := fun _ => false
  have perRow (t : V) : (cost Y t - cost X t) * point flags t ≤ cost hi t - cost lo t := by
    cases kind : wires t with
    | inl b => simp [cost, zeroCosts, enabled, kind]
    | inr i =>
      cases hX : X i <;> cases hY : Y i <;> cases picked : flags t <;>
        norm_num [cost, hi, lo, zeroCosts, enabled, point, kind, hX, hY, picked]
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun t _ => perRow t)
  simp only [sub_mul, Finset.sum_sub_distrib] at total
  have high : (∑ t, cost hi t) ≤ upper := (inside hi).2
  have low : lower ≤ ∑ t, cost lo t := (inside lo).1
  change weightedScore (cost Y) (point flags) ≤ weightedScore (cost X) (point flags)+(upper-lower)
  unfold weightedScore
  linarith only [total, high, low]

end PEqualNP.ResolutionCover.RationalSimulation
