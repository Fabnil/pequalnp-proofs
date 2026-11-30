import MatchingMidpointBudget

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (ApproximatesBalanced RankInput rankProbe rank_cover_probe_value)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (matchingPolytope point selectedCoordinates weightedScore)
open ScaledMaxPlus

/-- For prescribed polynomial gate degree, an exponential odd-set bound
gives a concrete inverse-log-square midpoint error on tractable boards. -/
theorem matching_inverse_log_square_midpoint_gap (m j r k c K : ℕ)
    (even : Even (m+1)) (nLarge : 5 ≤ m+1) (nEq : m+1 = j*r)
    (rPos : 0<r) (kPos : 0<k) (cPos : 0<c) (Kpos : 0<K)
    (jLarge : (5*k+4)*c ≤ j) (sizeGirth : 22184*(m+1)^2 ≤ 2^(2*r))
    (hard : PerfectMatchingOddRelaxationBound m (345/(K:ℝ)) (2^((m+1)/c))) :
    ∃ (B : Finset Triple) (q : ℕ) (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)),
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧
      B.card = 2*q ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) ∧
      ∀ s (C : Circuit ↥B s), SharedMinusUnit C →
        ApproximatesBalanced B (fun w => eval C w C.output) 0 →
        eval C (fun _ => 1) C.output ≤ (q:ℝ) → eval C (fun _ => 2) C.output ≤ 2*(q:ℝ) →
        C.maximumGates.card ≤ B.card^k →
        let E : ℕ := B.card/(K*2773*j^2*B.card.log2^2)
        ∃ b, Satisfies b (perfectCNF B) ∧
          let w := rankProbe (selectedCoordinates b)
          eval C (halfWeight w) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 ∧
          ∀ z : Flow s, Feasible C C.output z → affineEval w (flowPoint C z) = eval C w C.output →
            2*(E:ℝ) < NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  obtain ⟨R,B,q,A,rLower,_rUpper,lower,_upper,logLower,logUpper,connected,girth,qLarge,half,banks,degree,
    possible,image,vertices,guarantee⟩ := matching_affine_midpoint_odd_budget m r K even nLarge rPos Kpos sizeGirth
  refine ⟨B,q,A,connected,girth,logLower,logUpper,half,degree,possible,image,vertices,?_⟩
  intro s C shape correct bottom top size
  let E : ℕ := B.card/(K*2773*j^2*B.card.log2^2)
  have nBound : m+1 ≤ j*B.card.log2 := nEq.symm ▸ Nat.mul_le_mul_left j logLower
  have budget : K*(2773*(m+1)^2)*E ≤ B.card := matching_midpoint_log_square_floor nBound
  have copies : 1 ≤ R := (by positivity : 0 < (2:ℕ)^r).trans_le rLower
  have dim : (m+1)^2 ≤ B.card := by
    have bound := (Nat.mul_le_mul_left ((m+1)^2) copies).trans lower
    simpa only [mul_one] using bound
  have count := matching_midpoint_polynomial_budget_lt nEq rPos kPos cPos jLarge
    (by omega : 0 < B.card) logUpper dim size (le_refl (2^((m+1)/c)))
  have upper (w) (legal : RankInput B q w) : ∃ b, Satisfies b (perfectCNF B) ∧
      eval C w C.output ≤ weightedScore w (point b)+0 :=
    (correct w ((rankInput_iff_balancedInput half w).mp legal)).2
  have nonnegative : (0:ℝ) ≤ E := Nat.cast_nonneg E
  obtain ⟨b,valid,gap,loads⟩ := guarantee s C E (2^((m+1)/c)) 0 0 0 shape upper
    (by simpa only [add_zero] using bottom) (by simpa only [add_zero] using top)
    (by simpa only [add_zero] using nonnegative) (by simpa only [mul_zero] using nonnegative)
    budget hard count
  refine ⟨b,valid,gap,?_⟩
  obtain ⟨legal,score⟩ := rank_cover_probe_value banks b valid
  have binaryPeak := (correct _ ((rankInput_iff_balancedInput half _).mp legal)).1 b valid
  rw [score,add_zero] at binaryPeak
  intro z feasible attains
  simpa only [sub_zero,mul_zero] using loads 0 (by simpa only [sub_zero] using binaryPeak) z feasible attains

end PEqualNP.ResolutionCover.MatchingStarCNF
