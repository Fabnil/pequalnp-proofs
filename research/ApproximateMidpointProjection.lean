import BalancedMidpointScores
import HalfWeightTransport
import CalibratedApproxCorrelation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open BalancedSlice (RankInput rankProbe)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation l1Distance l1Expansion matchingPolytope point
  selectedCoordinates weightedScore)

/-- The binary upper errors add under midpoint transport. The upper corner
and the midpoint deficits each contribute twice their original error. -/
theorem exists_approximate_half_weight_transport {B : Finset Triple} {q s E : ℕ}
    {upperErr bottomErr topErr δ : ℝ} (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    (upper : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧
      eval C w C.output ≤ weightedScore w (point b)+upperErr)
    (bottom : eval C (fun _ => 1) C.output ≤ (q:ℝ)+bottomErr)
    (top : eval C (fun _ => 2) C.output ≤ 2*(q:ℝ)+topErr)
    (peaks : ∀ b, Satisfies b (perfectCNF B) →
      3*(q:ℝ)/2-δ ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output)
    (upperBudget : upperErr+bottomErr ≤ (E:ℝ)) (topBudget : 2*topErr ≤ (E:ℝ))
    (peakBudget : 2*δ ≤ (E:ℝ)) :
    ∃ (t : ℕ) (D : Circuit ↥B t), t ≤ q+2*s+4 ∧ SharedMinusUnit D ∧
      D.maximumGates.card = C.maximumGates.card ∧
      RankCoverPeakCertificate B q (fun w => eval D w D.output) (E:ℝ) ∧
      eval D (fun _ => 3) D.output ≤ 3*(q:ℝ)+(E:ℝ) := by
  obtain ⟨t,D,size,basis,maxima,reads⟩ := exists_half_weight_transport C shape q
  have value (w : ↥B → ℝ) :
      eval D w D.output = 2*eval C (halfWeight w) C.output-(q:ℝ) :=
    reads w
  refine ⟨t,D,size,basis,maxima,⟨?_,?_⟩,?_⟩
  · intro w legal
    obtain ⟨b,valid,bound⟩ := upper w legal
    refine ⟨b,valid,?_⟩
    change eval D w D.output ≤ _
    rw [value]
    linarith only [eval_halfWeight_le C w C.output, bottom, bound, upperBudget]
  · intro b valid
    change _ ≤ eval D (rankProbe (selectedCoordinates b)) D.output
    rw [value]
    linarith only [peaks b valid, peakBudget]
  · have halfThree : halfWeight (fun _ : ↥B => (3:ℝ)) = fun _ => (2:ℝ) := by
      funext t
      norm_num [halfWeight]
    rw [value, halfThree]
    linarith only [top, topBudget]

/-- Approximate binary endpoints and cover midpoints give a small
formulation in the full ℓ₁ neighborhood of any linear projection. -/
theorem approximate_midpoint_projection_formulation {B : Finset Triple} {W : Type} [Fintype W]
    {target : Set (W → ℝ)} {q s E : ℕ} {upperErr bottomErr topErr δ α : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card = 2*q)
    (room : 3*(2*E+1) ≤ q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (upper : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧
      eval C w C.output ≤ weightedScore w (point b)+upperErr)
    (bottom : eval C (fun _ => 1) C.output ≤ (q:ℝ)+bottomErr)
    (top : eval C (fun _ => 2) C.output ≤ 2*(q:ℝ)+topErr)
    (peaks : ∀ b, Satisfies b (perfectCNF B) →
      3*(q:ℝ)/2-δ ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output)
    (upperBudget : upperErr+bottomErr ≤ (E:ℝ)) (topBudget : 2*topErr ≤ (E:ℝ))
    (peakBudget : 2*δ ≤ (E:ℝ))
    (projection : (↥B → ℝ) →ₗ[ℝ] (W → ℝ))
    (projects : projection '' matchingPolytope B = target) (nonneg : 0 ≤ α)
    (lipschitz : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y) :
    ∃ P : Set (W → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*Fintype.card W+3)) ∧
      target ⊆ P ∧ P ⊆ l1Expansion target (α*(345*(E:ℝ))) := by
  obtain ⟨t,D,_,basis,maxima,cert,calibration⟩ :=
    exists_approximate_half_weight_transport C shape upper bottom top peaks
      upperBudget topBudget peakBudget
  simpa only [maxima] using
    calibrated_approx_projection_formulation D basis half room banks degree (le_refl (E:ℝ))
      cert calibration projection projects nonneg lipschitz

/-- A full-peak error reduces the forced negative use by three times that
error, while a midpoint deficit contributes four times its size. -/
theorem minus_use_of_midpoint_deficit_with_peak_error {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (shape : SharedMinusUnit C) (w : V → ℝ) (cap : ∀ v, w v ≤ 2)
    {q δ peakErr : ℝ} (peak : 2*q-peakErr ≤ eval C w C.output)
    (deficit : eval C (halfWeight w) C.output ≤ 3*q/2-δ)
    (z : Flow s) (feasible : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output) :
    4*δ-3*peakErr ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  have lower : 2*(q-peakErr/2) ≤ eval C w C.output := by linarith only [peak]
  have middle : eval C (halfWeight w) C.output ≤ 3*(q-peakErr/2)/2-(δ-3*peakErr/4) := by
    linarith only [deficit]
  have bound := minus_use_of_midpoint_deficit C shape w cap lower middle z feasible attains
  linarith only [bound]

end PEqualNP.ResolutionCover.ScaledMaxPlus
