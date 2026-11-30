import HalfCoverFace
import RankCircuitLowerBound
import HalfCorrelationBoards

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (half_correlation_polytope_projection matchingPolytope readCoordinates correlationPolytope)
open scoped BigOperators

/-- The binary weight layer with exactly half twos suffices for the maximum
gate lower bound when all affine coefficients are produced by natural scales. -/
theorem matching_half_maximum_lower_bound (n h : ℕ) (nPos : 0<n) (hTwo : 2≤h) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 1764*2^h*(n+10*n*n)+1 ∧
      BoardConnected B ∧ NoShort h B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε : ℝ), NatMaxPlus C → ε<1 →
        ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,injective,projects⟩ :=
    half_correlation_polytope_projection n h nPos hTwo
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,
    matching_sat_of_projection B tap projects,injective,projects,?_⟩
  intro s C ε natural small approx
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w rank => approx w ((rankInput_iff_balancedInput half w).mp rank)
  exact rank_circuit_bound_of_projection C natural banks degree (by omega)
    (exactRankOptimizer_of_error_lt_one C natural small rankApprox) tap projects

private theorem half_board_cap {B : Finset Triple} {n h : ℕ} (nPos : 0<n)
    (upper : B.card ≤ 1764*2^h*(n+10*n*n)+1) : B.card ≤ 19405*2^h*n^2 := by
  have square : n ≤ n*n := by
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1≤n by omega)
  have unit : 1 ≤ (2:ℕ)^h*n^2 := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 1764*2^h*(n+10*n*n)+1 := upper
    _ ≤ 1764*2^h*(n*n+10*n*n)+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right square _)) _
    _ = 19404*2^h*n^2+1 := by ring
    _ ≤ 19404*2^h*n^2+2^h*n^2 := Nat.add_le_add_left unit _
    _ = _ := by ring

/-- The connected half-slice family can meet the cutoff log₂(T)/2 with a
quartic row bound in the parameter of the correlation polytope. -/
theorem matching_half_maximum_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε : ℝ), NatMaxPlus C → ε<1 →
        ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  let h := 17+2*n.log2
  let M : ℕ := 2^n.log2
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,hard⟩ :=
    matching_half_maximum_lower_bound n h nPos (by dsimp [h]; omega)
  have mLe : M ≤ n := Nat.log2_self_le nPos.ne'
  have twoM : n < 2*M := by
    have next : n < 2^(n.log2+1) := Nat.lt_log2_self
    simpa [M,pow_succ,Nat.mul_comm] using next
  have power : 2^h = 131072*M^2 := by
    dsimp [h,M]
    rw [pow_add,show 2*n.log2=n.log2+n.log2 by omega,pow_add,pow_two]
    norm_num
  have rows := half_board_cap nPos upper
  have goodPower : 19405*n^2 ≤ 2^h := calc
    _ ≤ 19405*(2*M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left twoM.le _)
    _ = 77620*M^2 := by ring
    _ ≤ 131072*M^2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := power.symm
  have sizePower : B.card ≤ 2^(2*h) := calc
    _ ≤ 19405*2^h*n^2 := rows
    _ = 2^h*(19405*n^2) := by ring
    _ ≤ 2^h*2^h := Nat.mul_le_mul_left _ goodPower
    _ = 2^(2*h) := by rw [← pow_add,show h+h=2*h by omega]
  have depth : B.card.log2 < 2*h+1 := (Nat.log2_lt (by omega : B.card ≠ 0)).2
    (sizePower.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have long : NoShort (B.card.log2/2) B := by
    intro l short
    exact girth l (by omega)
  have powerCap : 2^h ≤ 131072*n^2 := by
    rw [power]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mLe _)
  have finalCap : B.card ≤ 2543452160*n^4 := calc
    _ ≤ 19405*2^h*n^2 := rows
    _ ≤ 19405*(131072*n^2)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powerCap)
    _ = _ := by ring
  exact ⟨B,q,tap,lower,finalCap,connected,long,qThree,half,banks,degree,sat,injective,projects,hard⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
