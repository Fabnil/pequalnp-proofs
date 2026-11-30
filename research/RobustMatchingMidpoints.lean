import ApproximateMidpointProjection
import PerfectMatchingOddRelaxations

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (RankInput rankProbe rank_cover_probe_value)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead l1Distance l1Distance_averageRead_le matchingPolytope point
  selectedCoordinates weightedScore)
open ScaledMaxPlus

/-- An inverse-square-logarithmic error budget is compatible with the
shifted odd-set transfer on boards optimized by ordinary perfect matching. -/
theorem matching_affine_midpoint_odd_budget (m r K : ℕ) (even : Even (m+1))
    (nLarge : 5 ≤ m+1) (rPos : 0 < r) (Kpos : 0 < K)
    (sizeGirth : 22184*(m+1)^2 ≤ 2^(2*r)) :
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)),
      2^r ≤ R ∧ R ≤ 8*2^(2*r) ∧ (m+1)^2*R ≤ B.card ∧ B.card ≤ 2773*(m+1)^2*R ∧
      r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) ∧
      ∀ s (C : Circuit ↥B s) (E L : ℕ) (upperErr bottomErr topErr : ℝ),
        SharedMinusUnit C →
        (∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧
          eval C w C.output ≤ weightedScore w (point b)+upperErr) →
        eval C (fun _ => 1) C.output ≤ (q:ℝ)+bottomErr →
        eval C (fun _ => 2) C.output ≤ 2*(q:ℝ)+topErr →
        upperErr+bottomErr ≤ (E:ℝ) → 2*topErr ≤ (E:ℝ) →
        K*(2773*(m+1)^2)*E ≤ B.card →
        PerfectMatchingOddRelaxationBound m (345/(K:ℝ)) L →
        2*C.maximumGates.card+2*Fintype.card (Edge (m+1))+3 < L →
        ∃ b, Satisfies b (perfectCNF B) ∧
          let w := rankProbe (selectedCoordinates b)
          eval C (halfWeight w) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 ∧
          ∀ (η : ℝ), 2*(q:ℝ)-η ≤ eval C w C.output →
            ∀ z : Flow s, Feasible C C.output z → affineEval w (flowPoint C z) = eval C w C.output →
              2*(E:ℝ)-3*η < NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  obtain ⟨R,B,q,A,tap,rLower,rUpper,lower,upper,logLower,logUpper,connected,girth,qLarge,half,
    banks,degree,possible,injective,affineImage,_,projects,vertices⟩ :=
    matching_affine_switch_half_board_with_log_replicas m r even rPos sizeGirth
  refine ⟨R,B,q,A,rLower,rUpper,lower,upper,logLower,logUpper,connected,girth,qLarge,half,banks,
    degree,possible,affineImage,vertices,?_⟩
  intro s C E L upperErr bottomErr topErr shape evaluations bottom top upperBudget topBudget budget hard small
  have rPositive : 0<R := (by positivity : 0<2^r).trans_le rLower
  let factor := 2773*(m+1)^2
  have factorPos : 0<factor := by dsimp only [factor]; positivity
  have scaled : K*E ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ factorPos
    calc
      _ = K*(2773*(m+1)^2)*E := by dsimp only [factor]; ring
      _ ≤ B.card := budget
      _ ≤ factor*R := upper
      _ = _ := Nat.mul_comm _ _
  have within : E ≤ R := (by
    simpa only [one_mul] using Nat.mul_le_mul_right E (show 1 ≤ K from Kpos) : E ≤ K*E).trans scaled
  have square : 18 ≤ (m+1)^2 := (by decide : 18 ≤ 5^2).trans (Nat.pow_le_pow_left nLarge 2)
  have many : 18*R ≤ B.card := (Nat.mul_le_mul_right R square).trans lower
  have room : 3*(2*E+1) ≤ q := by omega

  have existsGap : ∃ b, Satisfies b (perfectCNF B) ∧
      eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 := by
    by_contra! peaks
    have contract (x y : ↥B → ℝ) :
        l1Distance (averageRead tap x) (averageRead tap y) ≤ (R:ℝ)⁻¹*l1Distance x y := by
      rw [← div_eq_inv_mul]
      exact l1Distance_averageRead_le tap injective rPositive x y
    have peakBudget : 2*((E:ℝ)/2) ≤ (E:ℝ) := by linarith
    obtain ⟨P,⟨form⟩,inside,outside⟩ := approximate_midpoint_projection_formulation C shape half room
      banks degree evaluations bottom top peaks upperBudget topBudget peakBudget
      (averageRead tap) projects (by positivity) contract
    have shrink : (R:ℝ)⁻¹*(345*(E:ℝ)) ≤ 345/(K:ℝ) := by
      have rReal : 0 < (R:ℝ) := by exact_mod_cast rPositive
      have kReal : 0 < (K:ℝ) := by exact_mod_cast Kpos
      have enough : (K:ℝ)*(E:ℝ) ≤ R := by exact_mod_cast scaled
      rw [← div_eq_inv_mul, div_le_div_iff₀ rReal kReal]
      nlinarith only [enough]
    have bounded := hard _ P form inside (fun U odd x hx => by
      have test := perfectMatching_odd_set_le_of_l1Expansion U odd (outside hx)
      linarith only [test,shrink])
    exact (not_le_of_gt small) bounded

  obtain ⟨b,fit,gap⟩ := existsGap
  refine ⟨b,fit,gap,?_⟩
  let w := rankProbe (selectedCoordinates b)
  have cap (v : ↥B) : w v ≤ 2 := by
    rcases (rank_cover_probe_value banks b fit).1.1 v with val | val <;> norm_num [w,val]
  intro η peak z feasible attains
  have usage := minus_use_of_midpoint_deficit_with_peak_error C shape w cap peak
    (δ := 3*(q:ℝ)/2-eval C (halfWeight w) C.output) (by linarith) z feasible attains
  change eval C (halfWeight w) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 at gap
  linarith only [usage,gap]

end PEqualNP.ResolutionCover.MatchingStarCNF
