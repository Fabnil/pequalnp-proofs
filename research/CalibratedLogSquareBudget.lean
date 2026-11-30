import CalibratedApproxCorrelation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead matchingPolytope correlationPolytope)

/-- Switch replicas with dimension `j*r` and an error budget controlled by
`2773*j*j` times the squared logarithm of the board size. -/
theorem matching_calibrated_switch_copy_log_square_budget
    (j r : ℕ) (jPos : 0 < j) (rPos : 0 < r) (nFive : 5 ≤ j*r)
    (sizeGirth : 22184*(j*r)*(j*r) ≤ 2^(2*r)) :
    let n := j*r
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin R → ↥B),
      r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧ B.card ≤ 22184*n*n*2^(2*r) ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) ε →
        eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ) →
        (2773*j*j)*B.card.log2^2*E ≤ B.card → CorrelationRelaxationBound n 345 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let n := j*r
  obtain ⟨R,B,q,tap,rLower,rUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,_⟩ := matching_switch_copy_bound_of_certificate n r nFive rPos sizeGirth
  have copiesPos : 0 < R := (by positivity : 0 < (2:ℕ)^r).trans_le rLower
  have square : 18 ≤ n*n := (show 18 ≤ 5*5 by decide).trans (Nat.mul_le_mul nFive nFive)
  have many : 18*R ≤ B.card := (Nat.mul_le_mul_right R square).trans lower
  have nonzero : B.card ≠ 0 := by omega
  have logLower : r ≤ B.card.log2 := by
    have atLeast : R ≤ B.card := by omega
    exact (Nat.le_log2 nonzero).mpr (rLower.trans atLeast)
  have cap : B.card ≤ 22184*n*n*2^(2*r) := calc
    _ ≤ 2773*n*n*(8*2^(2*r)) := upper.trans (Nat.mul_le_mul_left _ rUpper)
    _ = _ := by ring
  have powerCap : B.card ≤ 2^(4*r) := calc
    _ ≤ 22184*n*n*2^(2*r) := cap
    _ ≤ 2^(2*r)*2^(2*r) := Nat.mul_le_mul_right _ sizeGirth
    _ = _ := by rw [← pow_add, show 2*r+2*r=4*r by omega]
  have logUpper : B.card.log2 ≤ 4*r := by
    have beforeNext := (Nat.log2_lt nonzero).mpr
      (powerCap.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    omega
  refine ⟨R,B,q,tap,logLower,logUpper,cap,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,?_⟩
  intro k C E ε L shape error cert calibration budget hard
  have squaredLog : r^2 ≤ B.card.log2^2 := Nat.pow_le_pow_left logLower _
  have factorPos : 0 < 2773*n*n := by
    have nPos : 0 < n := Nat.mul_pos jPos rPos
    positivity
  have within : E ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ factorPos
    calc
      (2773*n*n)*E = (2773*j*j)*r^2*E := by dsimp [n]; ring
      _ ≤ (2773*j*j)*B.card.log2^2*E :=
        Nat.mul_le_mul_right E (Nat.mul_le_mul_left _ squaredLog)
      _ ≤ B.card := budget
      _ ≤ (2773*n*n)*R := upper
  exact calibrated_approx_bound_of_replicas C shape half banks degree error cert calibration
    copiesPos many within tap injective projects hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
