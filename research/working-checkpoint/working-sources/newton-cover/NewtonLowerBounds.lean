import FlowFormulation
import FlowSound
import FlowComplete
import PositiveSupport
import MatchingNewton

namespace PEqualNP.ResolutionCover.NewtonFlow

open Polytope (LinearFormulation matchingPolytope)
open PerfectCover (Triple)
open PEqualNP.Outside.L_meta_61145 (NoShort)

variable {V : Type} {s : Nat}

/-- The image of the gate-use flow polyhedron is exactly the Newton polytope. -/
theorem flowImage_eq_newton (C : Circuit V s) (root : Fin s) :
    flowPoint C '' {z | Feasible C root z} = C.newton root := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,valid,rfl⟩
    exact flow_sound_at C root valid
  · apply convexHull_min ?_ (flowImage_convex C root)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,valid,point⟩ := flow_complete_at C root hp
    exact ⟨z,valid,point⟩

/-- Only additions require inequalities in the extended formulation, two at each gate. -/
theorem newton_formulation (C : Circuit V s) (g : Fin s) :
    Nonempty (LinearFormulation (C.newton g) (2*(additions C).card)) :=
  formulation_of_flowImage C g (flowImage_eq_newton C g)

/-- The Newton polytope of a real monotone arithmetic output has the same formulation. -/
theorem real_arithmetic_newton_formulation (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) :
    Nonempty (LinearFormulation
      (convexHull ℝ (Circuit.exponent ''
        (↑(C.evaluate coefficient C.output).support : Set (V →₀ ℕ))))
      (2*(additions C).card)) := by
  rw [← C.newton_eq_convexHull_support coefficient positive C.output]
  exact newton_formulation C C.output

theorem matchingPolynomial_formulation (B : Finset Triple) (C : Circuit ↥B s)
    (coefficient : Fin s → ℝ) (positive : C.LeafPositive coefficient)
    (computes : C.evaluate coefficient C.output = matchingPolynomial B) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  have same := real_arithmetic_newton_formulation C coefficient positive
  rw [computes,matchingPolynomial_newton] at same
  exact same

/-- High-girth perfect 3DM enumerators require exponentially many monotone additions
in the correlation input parameter. -/
theorem matching_polynomial_addition_bound (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    Polytope.correlation_matching_extension_bound n h nPos hTwo
  refine ⟨B,k,lower,upper,girth,kpos,parts,degree,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hard (2*(additions C).card) E

/-- Under logarithmic incidence girth, the addition bound holds with n=2^h. -/
theorem matching_polynomial_addition_growing_girth (h : Nat) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        (3/2 : ℝ)^(2^h) ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    Polytope.correlation_matching_growing_girth h hTwo
  refine ⟨B,k,lower,upper,girth,kpos,parts,degree,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hard (2*(additions C).card) E

/-- The stronger stable-set inequality bound also transfers to addition gates. -/
theorem stableSet_matching_polynomial_addition_bound {n : Nat} (G : SimpleGraph (Fin n))
    (nTwo : 2 ≤ n) (d h : Nat) (hTwo : 2 ≤ h)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d) (c : ℝ) (cpos : 0 < c)
    (hard : ∀ r : Nat, LinearFormulation (Polytope.stableSetPolytope G) r →
      Real.exp (c*(n : ℝ)/Real.log n) ≤ (r : ℝ)) :
    ∃ (B : Finset Triple) (k : Nat),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        Real.exp (c*(B.card : ℝ)/(294*(1+2*(d : ℝ))*(2 : ℝ)^h*Real.log B.card)) ≤
          2*((additions C).card : ℝ) := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degreeB,hardB⟩ :=
    Polytope.stableSet_matching_extension_bound G nTwo d h hTwo degree c cpos hard
  refine ⟨B,k,lower,upper,girth,kpos,parts,degreeB,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hardB (2*(additions C).card) E

end PEqualNP.ResolutionCover.NewtonFlow
