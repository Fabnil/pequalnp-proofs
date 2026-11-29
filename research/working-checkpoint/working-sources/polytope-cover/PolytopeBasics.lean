import BalancedPerfectCoverResolution

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PerfectCover (perfectCNF Triple)

variable {U V : Type}

/-- The real indicator vector of a Boolean assignment. -/
noncomputable def point (b : V → Bool) : V → ℝ :=
  fun v => if b v then 1 else 0

/-- The indicator vectors of the satisfying assignments. -/
noncomputable def satPoints (F : Set (Clause V)) : Set (V → ℝ) :=
  point '' {b | Satisfies b F}

noncomputable def satPolytope (F : Set (Clause V)) : Set (V → ℝ) :=
  convexHull ℝ (satPoints F)

/-- The convex hull of selections covering each vertex exactly once. -/
noncomputable def matchingPolytope (B : Finset Triple) : Set (↥B → ℝ) :=
  satPolytope (perfectCNF B)

/-- Read a fixed list of coordinates, allowing the same coordinate to be read more than once. -/
def readCoordinates (tap : V → U) : (U → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x v := x (tap v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem point_read (tap : V → U) (b : U → Bool) :
    readCoordinates tap (point b) = point (fun v => b (tap v)) := rfl

/-- A linear extended formulation with r inequalities. Equations specify the affine
subspace and are free. The projection to the original coordinates may be affine. -/
structure LinearFormulation (P : Set (V → ℝ)) (r : Nat) where
  dimension : Nat
  equations : Nat
  le : Fin r → ((Fin dimension → ℝ) →ᵃ[ℝ] ℝ)
  eq : Fin equations → ((Fin dimension → ℝ) →ᵃ[ℝ] ℝ)
  projection : (Fin dimension → ℝ) →ᵃ[ℝ] (V → ℝ)
  projects : projection '' {z | (∀ i, le i z ≤ 0) ∧ ∀ j, eq j z = 0} = P

/-- Compose affine projections without adding inequalities or equations. -/
noncomputable def LinearFormulation.project {P : Set (U → ℝ)} {Q : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) (f : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (same : f '' P = Q) :
    LinearFormulation Q r where
  dimension := E.dimension
  equations := E.equations
  le := E.le
  eq := E.eq
  projection := f.comp E.projection
  projects := by
    calc
      _ = f '' (E.projection '' _) := (Set.image_image _ _ _).symm
      _ = f '' P := congrArg (Set.image f) E.projects
      _ = Q := same

/-- Inequality lower bounds can be pulled back along any affine projection. -/
theorem inequality_bound_of_projection {P : Set (U → ℝ)} {Q : Set (V → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (same : f '' P = Q) {L : ℝ}
    (hard : ∀ r : Nat, LinearFormulation Q r → L ≤ (r : ℝ)) :
    ∀ r : Nat, LinearFormulation P r → L ≤ (r : ℝ) :=
  fun r E => hard r (E.project f same)

end PEqualNP.ResolutionCover.Polytope
