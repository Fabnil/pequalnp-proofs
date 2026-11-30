import FixedRowsScore

namespace PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

open PerfectCover (Triple perfectCNF boardEmbedding)
open Polytope (point matchingPolytope satPolytope satPoints)

variable {B D : Finset Triple}

/-- Copy existing row coordinates and insert constants on the new rows. -/
noncomputable def flagAffine (E : FixedCoverExtension B D) : (↥B → ℝ) →ᵃ[ℝ] (↥D → ℝ) := by
  classical
  exact AffineMap.pi fun t => if h : t.val ∈ B then AffineMap.proj ⟨t.val,h⟩
    else AffineMap.const ℝ (↥B → ℝ) (point E.fixed t)

theorem flagAffine_apply_point (E : FixedCoverExtension B D) (b : ↥B → Bool) :
    E.flagAffine (point b) = point (E.extend b) := by
  classical
  funext t
  rw [flagAffine, AffineMap.pi_apply]
  by_cases old : t.val ∈ B <;> simp [extend, old, point]

theorem flagAffine_image_matchingPolytope (E : FixedCoverExtension B D) :
    E.flagAffine '' matchingPolytope B = matchingPolytope D := by
  change E.flagAffine '' convexHull ℝ (satPoints (perfectCNF B)) = convexHull ℝ (satPoints (perfectCNF D))
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨b,fit,rfl⟩,rfl⟩
    exact ⟨E.extend b,E.extend_satisfies fit,(E.flagAffine_apply_point b).symm⟩
  · rintro ⟨b,fit,rfl⟩
    refine ⟨point (E.restrict b),⟨E.restrict b,E.restrict_satisfies fit,rfl⟩,?_⟩
    rw [flagAffine_apply_point]
    congr 1
    classical
    funext t
    by_cases old : t.val ∈ B
    · simp only [extend, dite_eq_left old, restrict, Function.comp_apply]
      exact congrArg b (Subtype.ext rfl)
    · rw [extend, dite_eq_right old]
      exact ((E.covers_iff b).mp fit).2 t old |>.symm

end PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension
