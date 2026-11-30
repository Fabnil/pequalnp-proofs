import CalibratedCoverPeaks
import RankOwnCoverProximity

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe rank_own_cover_proximity_of_peak)
open Polytope (LinearFormulation l1Distance l1Expansion matchingPolytope satPoints point
  selectedCoordinates weightedScore)
open scoped BigOperators

/-- Restrict the flow image by slope mass and by its value at the uniform
weight vector three, then project to the slopes. -/
noncomputable def approxCalibratedSlopes {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (q E : ℕ) : Set (V → ℝ) :=
  taggedInputSlope '' ((minusTaggedPolytope C ∩ {x | taggedSlopeMass x ≤ (q:ℝ)+2*(E:ℝ)}) ∩
    {x | 3*(q:ℝ)-3*(E:ℝ) ≤ taggedUniformValue 3 x})

theorem approxCalibratedSlopes_formulation {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (q E : ℕ) :
    Nonempty (LinearFormulation (approxCalibratedSlopes C q E) (2*C.maximumGates.card+2)) := by
  obtain ⟨form⟩ := minusTaggedPolytope_formulation C
  let mass := taggedSlopeMass.toAffineMap -
    AffineMap.const ℝ (V ⊕ Bool → ℝ) ((q:ℝ)+2*(E:ℝ))
  let value := AffineMap.const ℝ (V ⊕ Bool → ℝ) (3*(q:ℝ)-3*(E:ℝ)) -
    (taggedUniformValue 3).toAffineMap
  let sliced := (form.restrictLE mass).restrictLE value
  refine ⟨sliced.project taggedInputSlope.toAffineMap ?_⟩
  unfold approxCalibratedSlopes
  congr 1
  ext x
  change ((x ∈ minusTaggedPolytope C ∧ taggedSlopeMass x - ((q:ℝ)+2*(E:ℝ)) ≤ 0) ∧
      (3*(q:ℝ)-3*(E:ℝ)) - taggedUniformValue 3 x ≤ 0) ↔
    (x ∈ minusTaggedPolytope C ∧ taggedSlopeMass x ≤ (q:ℝ)+2*(E:ℝ)) ∧
      3*(q:ℝ)-3*(E:ℝ) ≤ taggedUniformValue 3 x
  simp only [sub_nonpos]

theorem matching_near_approxCalibratedSlopes {B : Finset Triple} {q E s : ℕ} {ε : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    (half : B.card = 2*q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (room : 3*(2*E+1) ≤ q) (error : ε ≤ (E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (calibration : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ)) :
    matchingPolytope B ⊆ l1Expansion (approxCalibratedSlopes C q E) (12*(E:ℝ)) := by
  obtain ⟨form⟩ := approxCalibratedSlopes_formulation C q E
  change convexHull ℝ (satPoints (perfectCNF B)) ⊆ l1Expansion (approxCalibratedSlopes C q E) _
  apply convexHull_min _ (form.l1Expansion _).convex
  rintro _ ⟨b,valid,rfl⟩
  let w := rankProbe (selectedCoordinates b)
  obtain ⟨z, feasible, attains⟩ := flow_attains C C.output w
  obtain ⟨p, legal, _, hits⟩ := exists_monomial_of_attaining_flow C shape w z feasible attains le_rfl
  let x := NewtonFlow.Circuit.exponent p
  let m : ℕ := ∑ t : ↥B, p (.inl t)
  let β : ℝ := (p (.inr true):ℝ) - (p minusCoordinate:ℝ)
  have member : x ∈ minusTaggedPolytope C := taggedExponent_mem legal
  have mass : taggedSlopeMass x = (m:ℝ) := taggedSlopeMass_exponent p
  have value : taggedUniformValue 3 x = β + 3*(m:ℝ) := by
    rw [taggedUniformValue_apply, mass]
    rfl
  have upper := (taggedUniformValue_le C shape 3 member).trans calibration
  rw [value] at upper
  have peak : 2*(q:ℝ)-ε ≤ eval C w C.output := cert.2 b valid
  have score : weightedScore w (fun t => (p (.inl t):ℝ)) ≤ 2*(m:ℝ) :=
    weight_le_twice_mass (selectedCoordinates b) (fun t => p (.inl t))
  change β + weightedScore w (fun t => (p (.inl t):ℝ)) = eval C w C.output at hits
  have massUpper : (m:ℝ) ≤ (q:ℝ)+2*(E:ℝ) := by
    linarith only [peak, hits, score, upper, error]
  have bias : -((5*E : ℕ):ℝ) ≤ β := by
    push_cast
    linarith only [peak, hits, score, massUpper, error]
  obtain ⟨massLower, near⟩ :=
    rank_own_cover_proximity_of_peak half banks degree room error cert.1 b valid peak
      (fun t => p (.inl t)) bias (fun probe _ => tagged_monomial_affine_le C shape legal probe) hits
  have massLowerReal : (q:ℝ)-2*(E:ℝ) ≤ (m:ℝ) := by
    have enough : 2*E ≤ q := by omega
    have lower : ((q-2*E:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast massLower
    push_cast [Nat.cast_sub enough] at lower
    exact lower
  have valueLower : 3*(q:ℝ)-3*(E:ℝ) ≤ taggedUniformValue 3 x := by
    rw [value]
    linarith only [peak, hits, score, massLowerReal, error]
  refine ⟨taggedInputSlope x,
    ⟨x,⟨⟨member,mass.trans_le massUpper⟩,valueLower⟩,rfl⟩,?_⟩
  rw [Polytope.l1Distance_comm]
  change l1Distance (fun t => (p (.inl t):ℝ)) (point b) ≤ _
  push_cast at near
  linarith only [near]

end PEqualNP.ResolutionCover.ScaledMaxPlus
