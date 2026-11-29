import BinaryFaceSupports
import ExposedFace
import UniformMatching

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open scoped BigOperators

variable {V : Type} [Fintype V] {s : ℕ}

/-- A circuit agrees with the optimum of the matching problem to within one unit
on every binary weighting. Its evaluation uses nonnegative integral exponents
and zero offsets. A bottom output is excluded by the finite-value witness. -/
def BinaryMatchingAccuracy (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  ∀ mask, ∃ m q : ℕ, tropicalValue C mask C.output = (m : WithBot ℕ) ∧
    MaxFor (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) mask q ∧
    |(m : ℝ) - (q : ℝ)| < 1

private theorem nat_eq_of_abs_sub_lt_one {m q : ℕ} (close : |(m : ℝ) - (q : ℝ)| < 1) :
    m = q := by
  have inequalities := abs_lt.mp close
  rcases lt_trichotomy m q with less | equal | greater
  · have gap : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt less
    linarith [inequalities.1]
  · exact equal
  · have gap : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt greater
    linarith [inequalities.2]

private noncomputable def coordinateSum : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : V, LinearMap.proj i

@[simp] private theorem coordinateSum_exponent (p : V →₀ ℕ) :
    coordinateSum (Circuit.exponent p) = (totalDegree p : ℝ) := by
  simp [coordinateSum, LinearMap.sum_apply, Circuit.exponent, totalDegree]

/-- Restricting the Newton polytope to its top-degree face requires one equation
and preserves the two-inequalities-per-maximum budget. -/
theorem topDegree_formulation (C : Circuit V s) (S : Set (V →₀ ℕ)) (k : ℕ)
    (bound : ∀ p ∈ C.monomials C.output, totalDegree p ≤ k)
    (degreeFace : C.monomials C.output ∩ {p | totalDegree p = k} = S) :
    Nonempty (LinearFormulation (convexHull ℝ (Circuit.exponent '' S)) (2*(additions C).card)) := by
  let A := C.monomials C.output
  have upper : ∀ x ∈ Circuit.exponent '' A, coordinateSum x ≤ (k : ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [coordinateSum_exponent]
    exact_mod_cast bound p hp
  have images : (Circuit.exponent '' A) ∩ {x | coordinateSum x = (k : ℝ)} =
      Circuit.exponent '' S := by
    rw [← degreeFace]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, level⟩
      change coordinateSum (Circuit.exponent p) = (k : ℝ) at level
      rw [coordinateSum_exponent] at level
      exact ⟨p, ⟨hp, by exact_mod_cast level⟩, rfl⟩
    · rintro ⟨p, ⟨hp, degree⟩, rfl⟩
      change totalDegree p = k at degree
      exact ⟨⟨p, hp, rfl⟩, by simp [degree]⟩
  obtain ⟨E⟩ := newton_formulation C C.output
  have cut := E.cut coordinateSum.toAffineMap (k : ℝ)
  change LinearFormulation (convexHull ℝ (Circuit.exponent '' A) ∩
    {x | coordinateSum x = (k : ℝ)}) (2*(additions C).card) at cut
  rw [convexHull_levelSet _ _ _ upper, images] at cut
  exact ⟨cut⟩

/-- Binary-cost optimization already yields a formulation for the polytope of
perfect matchings. The circuit can generate additional, dominated exponents. -/
theorem binary_matching_formulation (B : Finset Triple) (C : Circuit ↥B s)
    (accuracy : BinaryMatchingAccuracy B C) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  let k := (B.image (fun t => t 0)).card
  have targets : {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} =
      (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) :=
    Set.ext fun x => (mem_matchingPolynomial_support B x).symm
  have optima : ∀ mask, ∃ m, MaxFor (C.monomials C.output) mask m ∧
      MaxFor {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} mask m := by
    intro mask
    obtain ⟨m, q, actual, ideal, close⟩ := accuracy mask
    have same := nat_eq_of_abs_sub_lt_one close
    subst q
    exact ⟨m, (tropicalValue_eq_iff_maxFor C mask C.output m).mp actual, targets.symm ▸ ideal⟩
  obtain ⟨bound, face⟩ := topDegree_of_binary_optima
    (k := k) (fun b hb => card_selected_eq_of_perfect B b hb) optima
  rw [targets] at face
  rw [← matchingPolynomial_newton B]
  exact topDegree_formulation C _ k bound face

/-- Sparse balanced perfect 3DM contains feasible boards on which binary-cost
max-plus optimization requires exponentially many maximum gates. -/
theorem binary_matching_tropical_max_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), BinaryMatchingAccuracy B C →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, _, projection⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree,
    matching_sat_of_projection B tap projection, ?_⟩
  intro s C accuracy
  obtain ⟨E⟩ := binary_matching_formulation B C accuracy
  have corr := E.project (Polytope.readCoordinates tap).toAffineMap projection
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Polytope.correlation_inequality_bound_real corr

/-- Choosing n = 2^h gives logarithmic incidence girth in the board size. -/
theorem binary_matching_tropical_max_bound_growing_girth (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), BinaryMatchingAccuracy B C →
        (3/2 : ℝ)^(2^h) ≤ 2*((additions C).card : ℝ)+1 := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, hard⟩ :=
    binary_matching_tropical_max_bound n h npos hTwo
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, hard⟩

end PEqualNP.ResolutionCover.NewtonFlow
