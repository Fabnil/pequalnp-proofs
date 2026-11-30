import MatchingSupportSeparation

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open scoped BigOperators

/-- An additive support slack valid in every real direction can be removed by scaling. -/
theorem mem_matchingPolytope_of_scores_slack (B : Finset Triple) (x : ↥B → ℝ) (δ : ℝ)
    (attains : ∀ w, ∃ b, Satisfies b (perfectCNF B) ∧
      weightedScore w x ≤ weightedScore w (point b)+δ) : x ∈ matchingPolytope B := by
  classical
  apply mem_matchingPolytope_of_scores B x
  intro w
  let feasible := Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B))
  have mem_iff (b : ↥B → Bool) : b ∈ feasible ↔ Satisfies b (perfectCNF B) := by
    simp [feasible]
  obtain ⟨seed,fit,_⟩ := attains w
  obtain ⟨best,valid,maximal⟩ := Finset.exists_max_image feasible
    (fun b => weightedScore w (point b)) ⟨seed,(mem_iff seed).mpr fit⟩
  refine ⟨best,(mem_iff best).mp valid,?_⟩
  by_contra! exceeds
  let gap := weightedScore w x - weightedScore w (point best)
  have gap_pos : 0 < gap := sub_pos.mpr exceeds
  let scale := (|δ|+1)/gap
  have scale_pos : 0 < scale := div_pos (by positivity) gap_pos
  have scaled_gap : scale*gap = |δ|+1 := div_mul_cancel₀ _ gap_pos.ne'
  have score_scale (y : ↥B → ℝ) :
      weightedScore (fun i => scale*w i) y = scale*weightedScore w y := by
    simp only [weightedScore,mul_assoc,Finset.mul_sum]
  obtain ⟨candidate,good,upper⟩ := attains (fun i => scale*w i)
  rw [score_scale,score_scale] at upper
  have ordered := mul_le_mul_of_nonneg_left (maximal candidate ((mem_iff candidate).mpr good))
    scale_pos.le
  have small : scale*gap ≤ δ := by
    rw [show gap = weightedScore w x - weightedScore w (point best) from rfl,mul_sub]
    linarith only [upper,ordered]
  rw [scaled_gap] at small
  linarith only [small,le_abs_self δ]

end PEqualNP.ResolutionCover.Polytope
