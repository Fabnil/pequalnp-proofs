import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open CorrelationTrace (Pair)
open PerfectCover (Triple)

theorem l1Distance_triangle {W : Type} [Fintype W] (x y z : W → ℝ) :
    l1Distance x z ≤ l1Distance x y + l1Distance y z := by
  unfold l1Distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
  exact abs_add_le _ _

/-- Project an approximate matching formulation before expanding it. The
projection scales both distances and the expansion cost depends on its target. -/
theorem projection_formulation_of_l1_proximity {B : Finset Triple} {W : Type} [Fintype W]
    {r : ℕ} {raw : Set (↥B → ℝ)} {target : Set (W → ℝ)}
    (base : LinearFormulation raw r) (nearRadius farRadius α : ℝ) (nonneg : 0 ≤ α)
    (nearSlopes : matchingPolytope B ⊆ l1Expansion raw nearRadius)
    (nearMatching : raw ⊆ l1Expansion (matchingPolytope B) farRadius)
    (projection : (↥B → ℝ) →ₗ[ℝ] (W → ℝ))
    (lip : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y)
    (projects : projection '' matchingPolytope B = target) :
    ∃ P : Set (W → ℝ),
      Nonempty (LinearFormulation P (r+2*Fintype.card W+1)) ∧ target ⊆ P ∧
      P ⊆ l1Expansion target (α*(nearRadius+farRadius)) := by
  let projected := projection '' raw
  let P := l1Expansion projected (α*nearRadius)
  let form : LinearFormulation projected r := base.project projection.toAffineMap rfl
  refine ⟨P, ⟨form.l1Expansion (α*nearRadius)⟩, ?_, ?_⟩
  · rw [← projects]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,close⟩ := nearSlopes hx
    exact ⟨projection z, ⟨z,hz,rfl⟩, (lip x z).trans (mul_le_mul_of_nonneg_left close nonneg)⟩
  · rintro x ⟨_,⟨z,hz,rfl⟩,close⟩
    obtain ⟨u,hu,far⟩ := nearMatching hz
    refine ⟨projection u, ?_, ?_⟩
    · rw [← projects]
      exact ⟨u,hu,rfl⟩
    · have second := (lip z u).trans (mul_le_mul_of_nonneg_left far nonneg)
      have triangle := l1Distance_triangle x (projection z) (projection u)
      rw [mul_add]
      linarith only [close, second, triangle]

/-- Coordinatewise correlation slacks inherit the projected `l1` error. -/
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
  obtain ⟨P,⟨form⟩,contains,near⟩ := projection_formulation_of_l1_proximity
    base nearRadius farRadius α nonneg nearSlopes nearMatching projection lip projects
  have count : r+2*Fintype.card (Pair n)+1 = r+2*(n*n)+1 := by
    simp only [Fintype.card_prod,Fintype.card_fin]
  refine ⟨P,⟨count ▸ form⟩,contains,?_⟩
  intro a x hx
  obtain ⟨u,hu,close⟩ := near hx
  have difference := (abs_le.mp ((slack_l1_lipschitz a x u).trans close)).1
  linarith only [difference,slack_nonnegative a u hu]

end PEqualNP.ResolutionCover.Polytope
