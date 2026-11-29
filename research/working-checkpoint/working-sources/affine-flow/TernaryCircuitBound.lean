import AffineFormulation
import OptimalFlow

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation weightedScore ternaryWeight TernaryUpper MatchingMaskTests
  matchingPolytope point maskedScore readCoordinates)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

/-- The linear objective supported on a single coordinate. -/
noncomputable def coordinateWeight (i : V) : V → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem weightedScore_coordinateWeight [Fintype V] (i : V) (x : V → ℝ) :
    weightedScore (coordinateWeight i) x = x i := by
  classical
  simp [weightedScore, coordinateWeight, ite_mul]

theorem weightedScore_scale [Fintype V] (c : ℝ) (w x : V → ℝ) :
    weightedScore (c • w) x = c * weightedScore w x := by
  simp [weightedScore, Finset.mul_sum, mul_assoc]

theorem weightedScore_mask [Fintype V] (b : V → Bool) (x : V → ℝ) :
    weightedScore (point b) x = maskedScore b x := by
  unfold weightedScore maskedScore Polytope.selectedCoordinates
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [point, hb]

/-- These one-sided tests use only ternary weight inputs. -/
structure TernaryMatchingChecks (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (C : Circuit ↥B s) : Prop where
  zero : eval C (fun _ => 0) C.output ≤ 0
  single : ∀ i, eval C (coordinateWeight i) C.output ≤ 1
  ones : eval C (fun _ => 1) C.output ≤ (k : ℝ)
  cover : ∀ b, Satisfies b (perfectCNF B) →
    (k : ℝ) ≤ eval C (point b) C.output ∧ eval C ((2 : ℝ) • point b) C.output ≤ 2*(k : ℝ)
  ternary : ∀ a, eval C (ternaryWeight tap a) C.output ≤ (k : ℝ)+1

/-- Take the slopes of feasible affine forms having intercept zero. -/
noncomputable def zeroInterceptSlopes (C : Circuit V s) (root : Fin s) : Set (V → ℝ) :=
  readCoordinates (some : V → Option V) '' (flowPolytope C root ∩ {p | p none = 0})

theorem zeroIntercept_formulation (C : Circuit V s) (root : Fin s) :
    Nonempty (LinearFormulation (zeroInterceptSlopes C root) (2*C.maximumGates.card)) := by
  obtain ⟨E⟩ := affine_flow_formulation C root
  let intercept : (Option V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none
  let cut := E.cut intercept.toAffineMap 0
  exact ⟨cut.project (readCoordinates (some : V → Option V)).toAffineMap rfl⟩

private theorem zeroIntercept_upper [Fintype V] (C : Circuit V s) (root : Fin s) (w x : V → ℝ)
    (hx : x ∈ zeroInterceptSlopes C root) : weightedScore w x ≤ eval C w root := by
  obtain ⟨p, ⟨feasible, bias⟩, rfl⟩ := hx
  change p none = 0 at bias
  obtain ⟨z, hz, rfl⟩ := feasible
  simpa [affineEval, readCoordinates, bias] using flow_sound C root z hz w

private theorem zeroIntercept_nonneg (C : Circuit V s) (root : Fin s) (x : V → ℝ)
    (hx : x ∈ zeroInterceptSlopes C root) (i : V) : 0 ≤ x i := by
  obtain ⟨p, ⟨feasible, _⟩, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := feasible
  exact flow_slopes_nonneg C root z hz i

/-- Checking a mask and its double forces an attaining affine form to have
zero intercept when the value at the zero weighting is at most zero. -/
theorem zeroIntercept_attains [Fintype V] (C : Circuit V s) (root : Fin s) (w : V → ℝ) (k : ℝ)
    (zero : eval C (fun _ => 0) root ≤ 0)
    (once : k ≤ eval C w root) (twice : eval C ((2 : ℝ) • w) root ≤ 2*k) :
    ∃ x ∈ zeroInterceptSlopes C root, k ≤ weightedScore w x := by
  obtain ⟨z, hz, attained⟩ := flow_attains C root w
  let p := flowPoint C z
  let x : V → ℝ := fun i => p (some i)
  have nonpos : p none ≤ 0 := by
    have bound := (flow_sound C root z hz (fun _ => 0)).trans zero
    simpa [affineEval, weightedScore, p] using bound
  have lower : k ≤ p none + weightedScore w x := once.trans_eq attained.symm
  have upper : p none + 2*weightedScore w x ≤ 2*k := by
    have bound := (flow_sound C root z hz ((2 : ℝ) • w)).trans twice
    simpa only [affineEval, weightedScore_scale, p, x] using bound
  have bias : p none = 0 := by linarith
  refine ⟨x, ⟨p, ⟨⟨z, hz, rfl⟩, bias⟩, rfl⟩, ?_⟩
  simpa only [bias, zero_add] using lower

/-- The tested circuit gives a relaxation obeying all hard objectives, with
two inequalities per maximum gate. -/
theorem ternary_checks_relaxation (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (C : Circuit ↥B s) (checks : TernaryMatchingChecks B k tap C) :
    ∃ P : Set (↥B → ℝ), Nonempty (LinearFormulation P (2*C.maximumGates.card)) ∧
      MatchingMaskTests B k P ∧ TernaryUpper tap (k : ℝ) P := by
  refine ⟨zeroInterceptSlopes C C.output, zeroIntercept_formulation C C.output, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx i
    refine ⟨zeroIntercept_nonneg C C.output x hx i, ?_⟩
    have bound := (zeroIntercept_upper C C.output (coordinateWeight i) x hx).trans (checks.single i)
    simpa only [weightedScore_coordinateWeight] using bound
  · intro x hx
    exact (zeroIntercept_upper C C.output (fun _ => 1) x hx).trans checks.ones
  · intro b hb
    obtain ⟨x, hx, score⟩ := zeroIntercept_attains C C.output (point b) (k : ℝ) checks.zero
      (checks.cover b hb).1 (checks.cover b hb).2
    exact ⟨x, hx, (weightedScore_mask b x) ▸ score⟩
  · intro a x hx _
    exact (zeroIntercept_upper C C.output (ternaryWeight tap a) x hx).trans (checks.ternary a)

end PEqualNP.ResolutionCover.ScaledMaxPlus
