import CalibratedSlopeProximity
import CorrelationL1Transfer
import SwitchCopyLogBudget

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation averageRead correlationPolytope l1Distance
  l1Distance_averageRead_le l1Expansion matchingPolytope slack slack_l1_lipschitz slack_nonnegative
  projection_formulation_of_l1_proximity)

/-- Retain the full ℓ₁ proximity after projecting the clipped slope polytope. -/
theorem calibrated_approx_projection_formulation {B : Finset Triple} {W : Type} [Fintype W]
    {target : Set (W → ℝ)} {q s E : ℕ} {ε α : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q)
    (room : 3*(2*E+1) ≤ q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (calibration : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ))
    (projection : (↥B → ℝ) →ₗ[ℝ] (W → ℝ))
    (projects : projection '' matchingPolytope B = target) (nonneg : 0≤α)
    (lipschitz : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y) :
    ∃ P : Set (W → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*Fintype.card W+3)) ∧
      target ⊆ P ∧ P ⊆ l1Expansion target (α*(345*(E:ℝ))) := by
  obtain ⟨base⟩ := approxCalibratedSlopes_formulation C q E
  have near := matching_near_approxCalibratedSlopes C shape half banks degree room error cert calibration
  have far := approxCalibratedSlopes_near_matching C shape half (by omega) banks degree error cert calibration
  have count : 2*C.maximumGates.card+2+2*Fintype.card W+1 =
      2*C.maximumGates.card+2*Fintype.card W+3 := by omega
  have radii : 12*(E:ℝ)+333*(E:ℝ) = 345*(E:ℝ) := by ring
  simpa only [count,radii] using projection_formulation_of_l1_proximity base _ _ α nonneg near far
    projection lipschitz projects

/-- A single approximate uniform upper evaluation suffices for a small shifted
correlation formulation, with arbitrary multiplicity at the negative gate. -/
theorem calibrated_approx_correlation_formulation {B : Finset Triple} {n q s E : ℕ}
    {ε α : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q)
    (room : 3*(2*E+1) ≤ q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (calibration : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ))
    (projection : (↥B → ℝ) →ₗ[ℝ] (Pair n → ℝ))
    (projects : projection '' matchingPolytope B = correlationPolytope n) (nonneg : 0≤α)
    (lipschitz : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3)) ∧
      correlationPolytope n ⊆ P ∧
      ∀ a x, x ∈ P → -(α*(345*(E:ℝ))) ≤ slack a x := by
  obtain ⟨P,⟨form⟩,inside,outside⟩ := calibrated_approx_projection_formulation C shape half
    room banks degree error cert calibration projection projects nonneg lipschitz
  refine ⟨P,⟨?_⟩,inside,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using form
  · intro a x hx
    obtain ⟨y,hy,close⟩ := outside hx
    have lower := (abs_le.mp ((slack_l1_lipschitz a x y).trans close)).1
    linarith only [lower,slack_nonnegative a y hy]

/-- Averaging disjoint copies turns the error budget into a constant
shift in the correlation inequalities. -/
theorem calibrated_approx_bound_of_replicas {B : Finset Triple} {n R q s E : ℕ} {ε L : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (calibration : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ))
    (copiesPos : 0<R) (many : 18*R ≤ B.card) (within : E≤R)
    (tap : Pair n × Fin R → ↥B) (injective : Function.Injective tap)
    (projects : averageRead tap '' matchingPolytope B = correlationPolytope n)
    (hard : CorrelationRelaxationBound n 345 L) :
    L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  have room : 3*(2*E+1) ≤ q := by omega
  have contract (x y : ↥B → ℝ) :
      l1Distance (averageRead tap x) (averageRead tap y) ≤ (R:ℝ)⁻¹*l1Distance x y := by
    rw [← div_eq_inv_mul]
    exact l1Distance_averageRead_le tap injective copiesPos x y
  obtain ⟨P,⟨form⟩,contains,shifted⟩ := calibrated_approx_correlation_formulation C shape half
    room banks degree error cert calibration (averageRead tap) projects (by positivity) contract
  have shift : (R:ℝ)⁻¹*(345*(E:ℝ)) ≤ 345 := by
    have copiesR : 0 < (R:ℝ) := by exact_mod_cast copiesPos
    have withinR : (E:ℝ) ≤ (R:ℝ) := by exact_mod_cast within
    rw [← div_eq_inv_mul, div_le_iff₀ copiesR]
    linarith only [withinR]
  exact (hard.mono_shift shift) _ P form contains shifted

/-- The internal switch replicas tolerate inverse-polylogarithmic relative
error while leaving the negative gate unrestricted. -/
theorem matching_calibrated_switch_copy_log_budget (m d : ℕ) (five : 5 ≤ m) (dPos : 0 < d) :
    let n := m^(d+1)
    let r := 2773*m^d+8+(d+1)*(m.log2+1)
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin R → ↥B),
      r ≤ B.card.log2 ∧ B.card ≤ 22184*n*n*2^(2*r) ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) ε →
        eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ) →
        E^d * B.card.log2^(2*(d+1)) ≤ B.card^d → CorrelationRelaxationBound n 345 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let n := m^(d+1)
  let r := 2773*m^d+8+(d+1)*(m.log2+1)
  obtain ⟨nFive,rPos,sizeGirth,logParam⟩ := switch_copy_log_parameters m d five
  obtain ⟨R,B,q,tap,rLower,rUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,_⟩ := matching_switch_copy_bound_of_certificate n r nFive rPos sizeGirth
  have copiesPos : 0 < R := (by positivity : 0 < (2:ℕ)^r).trans_le rLower
  have square : 18 ≤ n*n := (show 18 ≤ 5*5 by decide).trans (Nat.mul_le_mul nFive nFive)
  have many : 18*R ≤ B.card := (Nat.mul_le_mul_right R square).trans lower
  have logLower : r ≤ B.card.log2 := by
    have atLeast : R ≤ B.card := by omega
    exact (Nat.le_log2 (by omega : B.card ≠ 0)).mpr (rLower.trans atLeast)
  have cap : B.card ≤ 22184*n*n*2^(2*r) := calc
    _ ≤ 2773*n*n*(8*2^(2*r)) := upper.trans (Nat.mul_le_mul_left _ rUpper)
    _ = _ := by ring
  refine ⟨R,B,q,tap,logLower,cap,connected,girth,qLarge,half,banks,degree,possible,injective,projects,?_⟩
  intro k C E ε L shape error cert calibration budget hard
  have within : E ≤ R :=
    switch_copy_log_budget_within (by omega) dPos (logParam.trans logLower) upper budget
  exact calibrated_approx_bound_of_replicas C shape half banks degree error cert calibration
    copiesPos many within tap injective projects hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
