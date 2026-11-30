import CalibratedCoverPeaks
import HalfCircuitLowerBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope readCoordinates correlationPolytope
  correlation_inequality_bound_real)

/-- On high-girth half-layer boards, a single additional uniform input
recovers an exponential bound without a restriction on negative reuse. -/
theorem matching_calibrated_cover_peaks_log_girth (n : ℕ) (nPos : 0 < n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card = 2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (u : ℝ), SharedMinusUnit C → 2 < u →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) 0 →
        eval C (fun _ => u) C.output ≤ u*(q:ℝ) →
          (3/2:ℝ)^n ≤ 2*(C.maximumGates.card:ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,possible,injective,projects,_⟩ :=
    matching_half_maximum_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,possible,injective,projects,?_⟩
  intro s C u shape above cert calibration
  obtain ⟨form⟩ := calibrated_cover_peak_formulation_of_uniform C shape above
    banks degree (by omega) cert calibration
  have correlation : LinearFormulation (correlationPolytope n) (2*C.maximumGates.card) :=
    form.project (readCoordinates tap).toAffineMap projects
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using correlation_inequality_bound_real correlation

end PEqualNP.ResolutionCover.ScaledMaxPlus
