import L1ProjectionWidth
import PerfectMatchingCoordinateRange

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PerfectCover (Triple)
open Polytope (l1Distance matchingPolytope matchingPolytope_projection_card_le)

/-- The column ℓ₁ mass of any linear projection to the complete-graph
perfect matching polytope pays for all edge-coordinate widths. -/
theorem perfectMatching_projection_l1_lower {B : Finset Triple} (m : ℕ)
    (even : Even (m+1)) (nLarge : 4 ≤ m+1)
    (projection : (↥B → ℝ) →ₗ[ℝ] (Edge (m+1) → ℝ)) (α : ℝ)
    (lip : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y)
    (projects : projection '' matchingPolytope B = PerfectMatchingPolytope m) :
    ((m+1).choose 2:ℝ) ≤ α*(B.card:ℝ) := by
  have endpoints (e : Edge (m+1)) :
      (∃ x ∈ PerfectMatchingPolytope m, x e = 0) ∧ (∃ y ∈ PerfectMatchingPolytope m, y e = 1) := by
    obtain ⟨x,y,hx,hy,zero,one⟩ := perfectMatching_coordinate_endpoints m even nLarge e
    exact ⟨⟨x,hx,zero⟩,⟨y,hy,one⟩⟩
  simpa only [CliqueValue.edgeCard] using matchingPolytope_projection_card_le projection α lip projects endpoints

/-- A certificate using the global Lipschitz bound to put the projected
error ball of radius `α*345E` below `ρ` must pay a quadratic edge budget. -/
theorem perfectMatching_projection_radius_budget {B : Finset Triple} (m E : ℕ)
    (even : Even (m+1)) (nLarge : 4 ≤ m+1)
    (projection : (↥B → ℝ) →ₗ[ℝ] (Edge (m+1) → ℝ)) (α ρ : ℝ)
    (lip : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y)
    (projects : projection '' matchingPolytope B = PerfectMatchingPolytope m)
    (radius : α*(345*(E:ℝ)) ≤ ρ) :
    345*((m+1).choose 2:ℝ)*(E:ℝ) ≤ ρ*(B.card:ℝ) := calc
  _ = ((m+1).choose 2:ℝ)*(345*(E:ℝ)) := by ring
  _ ≤ (α*(B.card:ℝ))*(345*(E:ℝ)) :=
    mul_le_mul_of_nonneg_right (perfectMatching_projection_l1_lower m even nLarge projection α lip projects)
      (by positivity)
  _ = (α*(345*(E:ℝ)))*(B.card:ℝ) := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right radius (by positivity)

end PEqualNP.ResolutionCover.MatchingStarCNF
