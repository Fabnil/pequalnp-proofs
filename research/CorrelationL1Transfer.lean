import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open CorrelationTrace (Pair)
open PerfectCover (Triple)

/-- Project an approximate matching formulation before expanding it. The
projection scales both distances and the expansion cost depends on its target. -/
theorem correlation_formulation_of_l1_proximity {B : Finset Triple} {n r : ℕ}
    {raw : Set (↥B → ℝ)}
    (base : LinearFormulation raw r) (nearRadius farRadius α : ℝ) (nonneg : 0 ≤ α)
    (nearSlopes : matchingPolytope B ⊆ l1Expansion raw nearRadius)
    (nearMatching : raw ⊆ l1Expansion (matchingPolytope B) farRadius)
    (projection : (↥B → ℝ) →ₗ[ℝ] (Pair n → ℝ))
    (lip : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y)
    (projects : projection '' matchingPolytope B = correlationPolytope n) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (r+2*(n*n)+1)) ∧ correlationPolytope n ⊆ P ∧
      ∀ a x, x ∈ P → -(α*(nearRadius+farRadius)) ≤ slack a x := by
  let projected := projection '' raw
  let P := l1Expansion projected (α*nearRadius)
  let form : LinearFormulation projected r := base.project projection.toAffineMap rfl
  have count : r+2*Fintype.card (Pair n)+1 = r+2*(n*n)+1 := by
    simp only [Fintype.card_prod,Fintype.card_fin]
  have expanded : LinearFormulation P (r+2*(n*n)+1) := count ▸ form.l1Expansion (α*nearRadius)
  refine ⟨P,⟨expanded⟩,?_,?_⟩
  · rw [← projects]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,close⟩ := nearSlopes hx
    exact ⟨projection z,⟨z,hz,rfl⟩,(lip x z).trans (mul_le_mul_of_nonneg_left close nonneg)⟩
  · intro a x hx
    obtain ⟨y,⟨z,hz,rfl⟩, close⟩ := hx
    obtain ⟨u,hu,far⟩ := nearMatching hz
    have corPoint : projection u ∈ correlationPolytope n := by
      rw [← projects]
      exact ⟨u,hu,rfl⟩
    have first := (abs_le.mp ((slack_l1_lipschitz a x (projection z)).trans close)).1
    have second := (abs_le.mp ((slack_l1_lipschitz a (projection z) (projection u)).trans
      ((lip z u).trans (mul_le_mul_of_nonneg_left far nonneg)))).1
    rw [mul_add]
    linarith only [first,second,slack_nonnegative a (projection u) corPoint]

end PEqualNP.ResolutionCover.Polytope
