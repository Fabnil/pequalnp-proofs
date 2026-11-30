import PerfectCoverTernaryRelaxations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open scoped BigOperators

/-- Finite perfect-cover hulls are determined by their linear support values. -/
theorem mem_matchingPolytope_of_scores (B : Finset Triple) (x : ↥B → ℝ)
    (attains : ∀ w, ∃ b, Satisfies b (perfectCNF B) ∧
      weightedScore w x ≤ weightedScore w (point b)) : x ∈ matchingPolytope B := by
  classical
  by_contra missing
  have finite : (satPoints (perfectCNF B)).Finite := by
    refine (Set.finite_range (point : (↥B → Bool) → ↥B → ℝ)).subset ?_
    rintro _ ⟨b,_,rfl⟩
    exact ⟨b,rfl⟩
  have closed : IsClosed (matchingPolytope B) := finite.isClosed_convexHull ℝ
  have convex : Convex ℝ (matchingPolytope B) := convex_convexHull _ _
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point convex closed missing
  let w (i : ↥B) := f (Pi.single i (1:ℝ))
  have expand (y : ↥B → ℝ) : (∑ i, y i • Pi.single i (1:ℝ)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have same (y : ↥B → ℝ) : weightedScore w y = f y := calc
    _ = ∑ i, y i • f (Pi.single i (1:ℝ)) := by
      simp [weightedScore, w, smul_eq_mul, mul_comm]
    _ = f (∑ i, y i • Pi.single i (1:ℝ)) := by simp
    _ = _ := by rw [expand]
  obtain ⟨cover,good,le⟩ := attains w
  have inside : point cover ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨cover,good,rfl⟩
  rw [same x, same (point cover)] at le
  exact (not_lt_of_ge le) ((below _ inside).trans above)

end PEqualNP.ResolutionCover.Polytope
