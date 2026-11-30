import AverageMatchingCoordinates
import MinusReuseCorrelation
import ReplicatedHalfBoards

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation averageRead averageRead_image_eq_convexHull correlationPolytope
  correlationVertex l1Distance l1Distance_averageRead_le matchingPolytope readCoordinates slack)

/-- Jointly distinct replicas allow the average projection to divide the
shift by their number, with the same count of inequalities. -/
theorem averaged_minus_reuse_formulation {B : Finset Triple} {n R q s K E : ℕ} {ε : ℝ}
    (rPos : 0<R) (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    (half : B.card=2*q) (qLarge : 3≤q) (room : 3*(2*E+1)≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) (tap : Pair n × Fin R → ↥B)
    (injective : Function.Injective tap)
    (projects : readCoordinates tap '' matchingPolytope B =
      convexHull ℝ (Set.range (fun x : Fin n → Bool => fun p : Pair n × Fin R => correlationVertex x p.1))) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3)) ∧
      correlationPolytope n ⊆ P ∧
      ∀ a x, x∈P → -((32*(K:ℝ)+78*(E:ℝ))/(R:ℝ)) ≤ slack a x := by
  have averageProjects : averageRead tap '' matchingPolytope B = correlationPolytope n :=
    averageRead_image_eq_convexHull tap rPos (matchingPolytope B) (@correlationVertex n) projects
  have contract (x y : ↥B → ℝ) :
      l1Distance (averageRead tap x) (averageRead tap y) ≤ (R:ℝ)⁻¹*l1Distance x y := by
    rw [← div_eq_inv_mul]
    exact l1Distance_averageRead_le tap injective rPos x y
  simp only [div_eq_inv_mul]
  exact minus_reuse_correlation_formulation_of_lipschitz C shape half qLarge room banks degree
    error approx witnesses (averageRead tap) averageProjects (by positivity) contract

/-- The averaged projection is available on connected boards with a
logarithmic incidence girth cutoff and exactly half their rows in a cover. -/
theorem matching_averaged_minus_reuse_log_girth (n R : ℕ) (nPos : 0<n) (rPos : 0<R) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin R → ↥B),
      n+n*n*R≤B.card ∧ B.card≤2543452160*n^4*R^2 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → 3*(2*E+1)≤q → ε≤(E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        CorrelationRelaxationBound n ((32*(K:ℝ)+78*(E:ℝ))/(R:ℝ)) L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qLarge,half,banks,degree,possible,injective,projects⟩ :=
    Polytope.replicated_half_log_girth n R nPos rPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qLarge,half,banks,degree,possible,injective,?_,?_⟩
  · exact averageRead_image_eq_convexHull tap rPos (matchingPolytope B) (@correlationVertex n) projects
  · intro s C K E ε L shape room error approx witnesses hard
    have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
      fun w allowed => approx w ((rankInput_iff_balancedInput half w).mp allowed)
    obtain ⟨P,⟨form⟩,contains,shifted⟩ := averaged_minus_reuse_formulation rPos C shape half
      qLarge room banks degree error rankApprox witnesses tap injective projects
    exact hard _ P form contains shifted

end PEqualNP.ResolutionCover.ScaledMaxPlus
