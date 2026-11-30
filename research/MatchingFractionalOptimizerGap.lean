import AffineBoardObjectives
import MatchingSwitchAffineBoards

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (rankProbe)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation affinePullbackWeights matchingPolytope point readCoordinates
  selectedCoordinates weightedScore weightedScore_affine_pullback weightedScore_le_on_convexHull)
open ScaledMaxPlus

/-- An optimal ordinary matching lifts to an optimal cover for the original
row weights, with an explicit reweighting of the graph edges. -/
theorem ordinary_matching_optimizer_lifts {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    (image : A '' PerfectMatchingPolytope m = matchingPolytope B)
    (vertices : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b)
    (w : ↥B → ℝ) (x : Edge (m+1) → Bool) (perfect : PerfectFlag x)
    (best : ∀ y, PerfectFlag y →
      weightedScore (affinePullbackWeights A w) (point y) ≤ weightedScore (affinePullbackWeights A w) (point x)) :
    ∃ b, Satisfies b (perfectCNF B) ∧
      weightedScore w (point b) = weightedScore w (A 0) + weightedScore (affinePullbackWeights A w) (point x) ∧
      ∀ c, Satisfies c (perfectCNF B) → weightedScore w (point c) ≤ weightedScore w (point b) := by
  obtain ⟨b, fit, maps⟩ := vertices x perfect
  refine ⟨b, fit, ?_, ?_⟩
  · rw [← maps, weightedScore_affine_pullback]
  · intro c valid
    have inside : point c ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨c,valid,rfl⟩
    rw [← image] at inside
    obtain ⟨z, member, lift⟩ := inside
    have upper := weightedScore_le_on_convexHull (affinePullbackWeights A w) (fun y hy => by
      obtain ⟨⟨d,good⟩,rfl⟩ := hy
      exact best d good) member
    rw [← lift, ← maps, weightedScore_affine_pullback A w z, weightedScore_affine_pullback A w (point x)]
    exact add_le_add le_rfl upper

/-- An extension-complexity bound for ordinary perfect matching forces a
midpoint error on a family whose weighted cover optimum itself reduces to
ordinary perfect matching. -/
theorem matching_affine_family_midpoint_gap (m : ℕ) (even : Even (m+1)) (L : ℕ)
    (hard : ∀ a, LinearFormulation (PerfectMatchingPolytope m) a → L ≤ a) :
    ∃ (B : Finset Triple) (q : ℕ) (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)),
      B.card ≤ (22184*262144)*(m+1)^4 ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) ∧
      ∀ s (C : Circuit ↥B s), SharedMinusUnit C →
        BalancedSlice.ApproximatesBalanced B (fun w => eval C w C.output) 0 →
        eval C (fun _ => 1) C.output ≤ (q:ℝ) → eval C (fun _ => 2) C.output ≤ 2*(q:ℝ) →
        2*C.maximumGates.card < L →
        ∃ b, Satisfies b (perfectCNF B) ∧
          eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output < 3*(q:ℝ)/2 := by
  obtain ⟨B,q,A,tap,upper,connected,girth,qThree,half,banks,degree,possible,_inj,image,projects,vertices⟩ :=
    matching_affine_switch_half_board m even
  refine ⟨B,q,A,upper,connected,girth,qThree,half,banks,degree,possible,image,vertices,?_⟩
  intro s C shape exactness bottom top small
  by_contra! peaks
  have rank : ApproximatesRankOptimizer B q (fun w => eval C w C.output) 0 :=
    fun w legal => exactness w ((rankInput_iff_balancedInput half w).mp legal)
  obtain ⟨form⟩ := midpoint_exact_matching_formulation C shape half qThree banks degree
    (rank.coverPeakCertificate banks) bottom top peaks
  exact (not_le_of_gt small) (hard _ (form.project (readCoordinates tap).toAffineMap projects))

end PEqualNP.ResolutionCover.MatchingStarCNF
