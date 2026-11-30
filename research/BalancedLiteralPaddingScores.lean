import ConnectedUnusedPadding
import MinPlusZeroTest

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open ConnectedGap (UnusedPadding)
open MinPlus (zeroCosts)
open PerfectCover (Triple boardEmbedding perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

private theorem literal_score_split {B D : Finset Triple} (included : B ⊆ D)
    (X : ↥B → Bool) (Y : ↥D → Bool) (reads : ∀ t : ↥B, Y (boardEmbedding included t) = X t)
    (lift : ↥D → Bool) :
    weightedScore (zeroCosts Y) (point lift) =
      weightedScore (zeroCosts X) (point (lift ∘ boardEmbedding included)) +
        ∑ t ∈ (Finset.univ : Finset ↥D).filter (fun t => t.val ∉ B), zeroCosts Y t * point lift t := by
  classical
  let old := (Finset.univ : Finset ↥D).filter fun t => t.val ∈ B
  let cost (t : ↥D) := zeroCosts Y t * point lift t
  have mapped : old = (Finset.univ : Finset ↥B).map (boardEmbedding included) := by
    ext t
    simp only [old, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun prior => ⟨⟨t.val, prior⟩, Subtype.ext rfl⟩, ?_⟩
    rintro ⟨u, rfl⟩
    exact u.property
  have oldCost : (∑ t ∈ old, cost t) =
      weightedScore (zeroCosts X) (point (lift ∘ boardEmbedding included)) := by
    rw [mapped, Finset.sum_map]
    unfold weightedScore
    apply Finset.sum_congr rfl
    intro t _
    simp only [cost, zeroCosts, reads t, point, Function.comp_apply]
  calc
    _ = (∑ t ∈ old, cost t) +
        ∑ t ∈ (Finset.univ : Finset ↥D).filter (fun t => t.val ∉ B), cost t :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : ↥D => t.val ∈ B) cost).symm
    _ = _ := by rw [oldCost]

/-- Restricting to the original rows can only decrease cost. -/
theorem padded_literal_cover_lower {B D : Finset Triple} (pad : UnusedPadding B D)
    (X : ↥B → Bool) (Y : ↥D → Bool) (reads : ∀ t : ↥B, Y (boardEmbedding pad.included t) = X t)
    (lift : ↥D → Bool) : weightedScore (zeroCosts X) (point (lift ∘ boardEmbedding pad.included)) ≤
      weightedScore (zeroCosts Y) (point lift) := by
  classical
  rw [literal_score_split pad.included X Y reads lift]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro t _
  apply mul_nonneg
  · cases bit : Y t <;> simp [zeroCosts, bit]
  · cases bit : lift t <;> simp [point, bit]

/-- Every old cover has an extension of the same cost. The extension avoids
the spare rows, and the remaining added rows cost zero. -/
theorem exists_padded_literal_cover_same_cost {B D : Finset Triple} (pad : UnusedPadding B D)
    (X : ↥B → Bool) (Y : ↥D → Bool) (reads : ∀ t : ↥B, Y (boardEmbedding pad.included t) = X t)
    (defaults : ∀ t : ↥D, t.val ∉ B → t.val ∉ pad.spare → Y t = true)
    {flags : ↥B → Bool} (valid : Satisfies flags (perfectCNF B)) :
    ∃ lift : ↥D → Bool, Satisfies lift (perfectCNF D) ∧
      weightedScore (zeroCosts Y) (point lift) = weightedScore (zeroCosts X) (point flags) := by
  classical
  obtain ⟨lift, fits, agrees, unused⟩ := pad.extendCover flags valid
  have extra : (∑ t ∈ (Finset.univ : Finset ↥D).filter (fun t => t.val ∉ B),
      zeroCosts Y t * point lift t) = 0 := by
    apply Finset.sum_eq_zero
    intro t mem
    have fresh := (Finset.mem_filter.mp mem).2
    by_cases spare : t.val ∈ pad.spare
    · simp [point, unused t spare]
    · simp [zeroCosts, defaults t fresh spare]
  refine ⟨lift, fits, ?_⟩
  rw [literal_score_split pad.included X Y reads lift, agrees, extra, add_zero]

end PEqualNP.ResolutionCover.RationalSimulation
