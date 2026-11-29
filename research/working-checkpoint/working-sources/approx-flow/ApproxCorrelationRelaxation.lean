import ExpandedFormulation
import ApproxMatchingWitness

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation l1Expansion l1Distance readCoordinates
  correlationPolytope matchingPolytope weightedScore ternaryWeight slack point satPoints)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

private noncomputable def onesLinear [Fintype V] : (Option V → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj none + ∑ i : V, LinearMap.proj (some i)

private theorem onesLinear_eq [Fintype V] (x : Option V → ℝ) :
    onesLinear x = affineEval (fun _ => 1) x := by
  simp [onesLinear, affineEval, weightedScore, LinearMap.sum_apply]

/-- Keep the feasible affine forms whose value at all ones reaches the target. -/
noncomputable def highAffineForms [Fintype V] (C : Circuit V s) (k ε : ℝ) : Set (Option V → ℝ) :=
  flowPolytope C C.output ∩ {p | k-ε ≤ affineEval (fun _ => 1) p}

theorem highAffineForms_formulation [Fintype V] (C : Circuit V s) (k ε : ℝ) :
    Nonempty (LinearFormulation (highAffineForms C k ε) (2*C.maximumGates.card+1)) := by
  obtain ⟨E⟩ := affine_flow_formulation C C.output
  let f : (Option V → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (k-ε) - onesLinear.toAffineMap
  have same : {p | f p ≤ 0} = {p | k-ε ≤ affineEval (fun _ => 1) p} := by
    ext p
    change (k-ε - onesLinear p ≤ 0) ↔ k-ε ≤ affineEval (fun _ => 1) p
    rw [onesLinear_eq, sub_nonpos]
  have cut := E.restrictLE f
  rw [same] at cut
  exact ⟨cut⟩

/-- A ternary additive approximation yields a formulation between the
correlation polytope and its shifted correlation halfspaces. The two-sided
coordinate error is absorbed using only 2n²+1 expansion inequalities. -/
theorem approximate_correlation_formulation (B : Finset Triple) (k : ℕ)
    (tap : Pair n ↪ ↥B) (bank : (B.image (fun t => t 0)).card = k)
    (reads : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (C : Circuit ↥B s) (ε : ℝ) (approx : ApproximatesTernaryOptimization B C ε) :
    ∃ K : Set (Pair n → ℝ),
      Nonempty (LinearFormulation K (2*C.maximumGates.card+2*(n*n)+2)) ∧
      correlationPolytope n ⊆ K ∧ ∀ a x, x ∈ K → -10*ε ≤ slack a x := by
  let proj := readCoordinates (fun i => some (tap i))
  let R := proj '' highAffineForms C (k : ℝ) ε
  let K := l1Expansion R (8*ε)
  obtain ⟨G⟩ := highAffineForms_formulation C (k : ℝ) ε
  let F : LinearFormulation R (2*C.maximumGates.card+1) := G.project proj.toAffineMap rfl
  have Fexp := F.l1Expansion (8*ε)
  have count : (2*C.maximumGates.card+1)+2*Fintype.card (Pair n)+1 =
      2*C.maximumGates.card+2*(n*n)+2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have expanded : LinearFormulation K (2*C.maximumGates.card+2*(n*n)+2) := count ▸ Fexp
  refine ⟨K, ⟨expanded⟩, ?_, ?_⟩
  · have generators : satPoints (perfectCNF B) ⊆ (readCoordinates tap) ⁻¹' K := by
      rintro _ ⟨b, valid, rfl⟩
      obtain ⟨z, feasible, high, near⟩ := approximate_flow_near_matching B k bank C ε approx b valid
      have inR : proj (flowPoint C z) ∈ R :=
        ⟨_, ⟨⟨z, feasible, rfl⟩, high⟩, rfl⟩
      refine ⟨proj (flowPoint C z), inR, ?_⟩
      change l1Distance (readCoordinates tap (point b))
        (readCoordinates tap (fun i => flowPoint C z (some i))) ≤ 8*ε
      rw [Polytope.l1Distance_comm]
      exact (Polytope.l1Distance_readCoordinates_le tap _ _).trans near
    have covered : matchingPolytope B ⊆ (readCoordinates tap) ⁻¹' K :=
      convexHull_min generators (expanded.convex.linear_preimage (readCoordinates tap))
    rw [← reads]
    rintro _ ⟨x, hx, rfl⟩
    exact covered hx
  · intro a x hx
    obtain ⟨y, hy, near⟩ := hx
    have lipschitz := (Polytope.slack_l1_lipschitz a x y).trans near
    obtain ⟨p, ⟨⟨z, feasible, rfl⟩, high⟩, rfl⟩ := hy
    have cap : eval C (ternaryWeight tap a) C.output ≤ (k : ℝ)+1+ε := by
      apply approx.upper _ (Polytope.ternaryWeight_values tap a)
      intro b valid
      have matchPoint : point b ∈ matchingPolytope B :=
        subset_convexHull ℝ _ ⟨b, valid, rfl⟩
      apply Polytope.ternaryUpper_matching B tap k reads a _ matchPoint
      rw [Polytope.matching_total B _ matchPoint, bank]
    have bound := (flow_sound C C.output z feasible (ternaryWeight tap a)).trans cap
    rw [affineEval, Polytope.weightedScore_ternaryWeight] at bound
    change (k : ℝ)-ε ≤ affineEval (fun _ => 1) (flowPoint C z) at high
    rw [affineEval] at high
    have slackY : -2*ε ≤ slack a (proj (flowPoint C z)) := by
      change -2*ε ≤ slack a (readCoordinates tap (fun i => flowPoint C z (some i)))
      linarith
    linarith [(abs_le.mp lipschitz).1]

/-- A lower bound for the pair COR(n) and the halfspaces shifted by delta.
The published Braun–Fiorini–Pokutta–Steurer bound is a hypothesis of the transfer. -/
def CorrelationRelaxationBound (n : ℕ) (delta L : ℝ) : Prop :=
  ∀ (r : ℕ) (K : Set (Pair n → ℝ)), LinearFormulation K r → correlationPolytope n ⊆ K →
    (∀ a x, x ∈ K → -delta ≤ slack a x) → L ≤ (r : ℝ)

/-- Transfer any lower bound for the shifted correlation relaxation to
ternary approximation by scaled max-plus with signed real constants. -/
theorem approximate_matching_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h)
    (ε L : ℝ) (hard : CorrelationRelaxationBound n (10*ε) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesTernaryOptimization B C ε →
        L ≤ ((2*C.maximumGates.card+2*(n*n)+2 : ℕ) : ℝ) := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, injective, reads⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  let t : Pair n ↪ ↥B := ⟨tap, injective⟩
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree, matching_sat_of_projection B tap reads, ?_⟩
  intro s C approx
  obtain ⟨K, ⟨E⟩, contains, shifted⟩ :=
    approximate_correlation_formulation B k t (parts 0) reads C ε approx
  exact hard _ K E contains (fun a x hx => by linarith [shifted a x hx])

/-- The same approximation bound on the family with logarithmic incidence girth. -/
theorem approximate_matching_growing_girth (h : ℕ) (hTwo : 2 ≤ h) (ε L : ℝ)
    (hard : CorrelationRelaxationBound (2^h) (10*ε) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesTernaryOptimization B C ε →
        L ≤ ((2*C.maximumGates.card+2*((2^h)*(2^h))+2 : ℕ) : ℝ) := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, lowerBound⟩ :=
    approximate_matching_maximum_lower_bound n h npos hTwo ε L hard
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, lowerBound⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
