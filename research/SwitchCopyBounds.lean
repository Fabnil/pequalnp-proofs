import SwitchReplicaBoards
import LargeGirthSwitch
import MinusReusePowerBudget
import MinusReuseCorrelation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists_with_moore)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead averageRead_image_eq_convexHull matchingPolytope correlationPolytope
  correlationVertex l1Distance l1Distance_averageRead_le switch_replica_half_board)

/-- The switches installed for girth also supply the correlation replicas.
The board has only linearly many rows per copy. -/
theorem matching_switch_copy_bound_of_certificate (n r : ℕ) (nFive : 5 ≤ n) (rPos : 0 < r)
    (sizeGirth : 22184*n*n ≤ 2^(2*r)) :
    ∃ (s : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin s → ↥B),
      2^r ≤ s ∧ s ≤ 8*2^(2*r) ∧ n*n*s ≤ B.card ∧ B.card ≤ 2773*n*n*s ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        K+E ≤ s → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  have nPos : 0 < n := by omega
  obtain ⟨s,sLower,sUpper,⟨S⟩⟩ := switch_exists_with_moore r rPos
  have sPos : 0 < s := (by positivity : 0 < (2:ℕ)^r).trans_le sLower
  obtain ⟨B,q,tap,_,upper,connected,long,qLarge,half,banks,degree,possible,injective,projects⟩ :=
    switch_replica_half_board n nPos sPos S
  have lower : n*n*s ≤ B.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
      Fintype.card_le_of_injective tap injective
  have rows : B.card ≤ 2^(2*(2*r)) := calc
    _ ≤ 2773*n*n*s := upper
    _ ≤ 2773*n*n*(8*2^(2*r)) := Nat.mul_le_mul_left _ sUpper
    _ = (22184*n*n)*2^(2*r) := by ring
    _ ≤ 2^(2*r)*2^(2*r) := Nat.mul_le_mul_right _ sizeGirth
    _ = _ := by rw [← pow_add,show 2*r+2*r=2*(2*r) by omega]
  have logBound := (Nat.log2_lt (by omega : B.card≠0)).2
    (rows.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have girth : NoShort (B.card.log2/2) B := by
    intro l cycle
    exact long l (by omega)
  have averageProjects : averageRead tap '' matchingPolytope B=correlationPolytope n :=
    averageRead_image_eq_convexHull tap sPos (matchingPolytope B) (@correlationVertex n) projects
  refine ⟨s,B,q,tap,sLower,sUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,averageProjects,?_⟩
  intro k C K E ε L shape error cert witnesses within hard
  have square : 18 ≤ n*n := (show 18 ≤ 5*5 by decide).trans (Nat.mul_le_mul nFive nFive)
  have many : 18*s ≤ B.card := (Nat.mul_le_mul_right s square).trans lower
  obtain ⟨room,distance⟩ := reuse_room_and_shift_of_sum_le_replicas sPos half many within
  have contract (x y : ↥B → ℝ) :
      l1Distance (averageRead tap x) (averageRead tap y) ≤ (s:ℝ)⁻¹*l1Distance x y := by
    rw [← div_eq_inv_mul]
    exact l1Distance_averageRead_le tap injective sPos x y
  obtain ⟨P,⟨form⟩,contains,shifted⟩ := minus_reuse_correlation_formulation_of_certificate C
    shape half qLarge room banks degree error cert witnesses (averageRead tap) averageProjects
    (by positivity) contract
  simp only [← div_eq_inv_mul] at shifted
  exact (hard.mono_shift distance) _ P form contains shifted

theorem matching_switch_copy_bound (n r : ℕ) (nFive : 5 ≤ n) (rPos : 0 < r)
    (sizeGirth : 22184*n*n ≤ 2^(2*r)) :
    ∃ (s : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin s → ↥B),
      2^r ≤ s ∧ s ≤ 8*2^(2*r) ∧ n*n*s ≤ B.card ∧ B.card ≤ 2773*n*n*s ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        K+E ≤ s → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ)  := by
  obtain ⟨s,B,q,tap,sLower,sUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,bound⟩ := matching_switch_copy_bound_of_certificate n r nFive rPos sizeGirth
  refine ⟨s,B,q,tap,sLower,sUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,?_⟩
  intro k C K E ε L shape error approx witnesses within hard
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w legal => approx w ((rankInput_iff_balancedInput half w).mp legal)
  exact bound k C K E ε L shape error (rankApprox.coverPeakCertificate banks) witnesses within hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
