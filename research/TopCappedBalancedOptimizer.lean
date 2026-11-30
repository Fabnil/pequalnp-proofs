import BalancedMaxAffineOptimizer
import TopCappedBooleanLift
import SignedUnitBalancedOptimizers
import BalancedComplementGrowth
import HalfCoverFace

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Search (KSAT)
open BalancedSlice (BalancedInput ApproximatesBalanced ExactRankOptimizer)
open ConnectedGap (BoardConnected)
open ExplicitReal ExplicitReal.BooleanLift ExplicitReal.MaxAffineLift ThresholdCNF
open PerfectCover (Triple perfectCNF)
open Polynomial
open scoped BigOperators

/-- Use precisely the thresholds that a cover can attain. The capped Boolean
lifts keep every summand at most one at the upper corner of the cube. -/
theorem exact_top_capped_integral_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s), BinaryMaxAffine C ∧
        IntegralUnitParameters C 1 ∧ DescriptionBound C (p.eval B.card) ∧
        ApproximatesBalanced B (fun w => ExplicitReal.eval C w C.output) 0 ∧
        ExplicitReal.eval C (fun _ => 2) C.output ≤ 2*((B.image (fun t => t 0)).card:ℝ) := by
  classical
  obtain ⟨a,decides⟩ := small
  let S : Polynomial ℕ := 3*(2+2*X+3*X^3)+8*a.comp board_threshold_length_bound
  let P : Polynomial ℕ := (X+X)*(S+3)+1
  refine ⟨P,?_⟩
  intro B degree possible
  let n := Fintype.card ↥B
  let limit := 2*(B.image (fun t => t 0)).card
  have labels : (B.image (fun t => t 0)).card ≤ B.card := Finset.card_image_le
  have room : limit ≤ n+n := by
    dsimp [limit,n]; rw [Fintype.card_coe]; omega
  have rankCap : B.card/2 ≤ Fintype.card ↥B := by rw [Fintype.card_coe]; omega
  let pulse (k : Fin limit) : Pulse n := k.castLE room
  have parts (k : Fin limit) :
      ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s), BinaryMaxAffine C ∧
        IntegralUnitParameters C 1 ∧ DescriptionBound C (S.eval B.card) ∧
        (∀ w, BalancedInput B w →
          ExplicitReal.eval C w C.output = thresholdValue B (decodeWeights w) (pulse k)) ∧
        ExplicitReal.eval C (fun _ => 2) C.output ≤ 1 := by
    obtain ⟨len,taps,f,gate,lenBound,correct⟩ :=
      exists_board_boolean_threshold_test B degree decides (pulse k)
    obtain ⟨s,C,shape,integral,cost,reads,bits⟩ :=
      exists_top_capped_boolean_lift taps gate (B.card/2) rankCap
    have aCap := polynomial_eval_mono a lenBound
    have budget : TopCappedRails.budget (Fintype.card ↥B)+8*a.eval len ≤ S.eval B.card := by
      simpa [S,TopCappedRails.budget,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_comp]
        using Nat.add_le_add_left (Nat.mul_le_mul_left 8 aCap) (3*(2+2*B.card+3*B.card^3))
    refine ⟨s,C,shape,integral,descriptionBound_le cost budget,?_,?_⟩
    · intro w legal
      have total : (∑ v, w v) = ((Fintype.card ↥B+B.card/2 : ℕ):ℝ) := by
        simpa only [Fintype.card_coe] using legal.2
      rw [reads w legal.1 total,correct (decodeWeights w)]
    · rcases bits (fun _ => 2) (fun _ => Or.inr rfl) with zero | one
      · rw [zero]
        norm_num
      · rw [one]
  choose sz D shape integral desc reads top using parts
  let values (i : Fin limit) (w : ↥B → ℝ) := ExplicitReal.eval (D i) w (D i).output
  obtain ⟨s,C,binary,parameters,cost,sum⟩ := exists_binary_circuit_sum limit (S.eval B.card) 1
    (by decide) values (fun _ => True)
    (fun i => ⟨sz i,D i,shape i,integral i,desc i,fun _ _ => rfl⟩)
  have budget : limit*(S.eval B.card+3)+1 ≤ P.eval B.card := by
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [n,Fintype.card_coe] using room)) 1
  refine ⟨s,C,binary,parameters,descriptionBound_le cost budget,?_,?_⟩
  · let F (w : ↥B → ℝ) := ∑ i : Fin limit, thresholdValue B (decodeWeights w) (pulse i)
    have optimum := approximatesOneTwo_zero_of_bounded_threshold_sum B limit room
      (boardCoverScore_le B) possible F (by
        intro x
        have identity : decodeWeights (fun t => if x t then 2 else 1) = x := by
          funext t
          cases h : x t <;> norm_num [decodeWeights,h]
        change (∑ i : Fin limit, thresholdValue B
          (decodeWeights (fun t => if x t then 2 else 1)) (pulse i)) = _
        rw [identity])
    intro w legal
    have agree : ExplicitReal.eval C w C.output = F w := by
      rw [sum w trivial]
      exact Finset.sum_congr rfl (fun k _ => reads k w legal)
    simpa only [agree] using optimum w legal.1
  · rw [sum _ trivial]
    calc
      _ ≤ ∑ _i : Fin limit, (1:ℝ) := Finset.sum_le_sum (fun k _ => top k)
      _ = (limit:ℝ) := by simp
      _ = _ := by simp [limit]

open ScaledMaxPlus in
theorem exact_top_capped_shared_minus_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s≤p.eval B.card ∧ SharedMinusUnit C ∧
        ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0 ∧
        ScaledMaxPlus.eval C (fun _ => 2) C.output ≤ 2*((B.image (fun t => t 0)).card:ℝ) := by
  obtain ⟨p,optimizes⟩ := exact_top_capped_integral_optimizers_of_ksat3_in_PPoly small
  let Q : Polynomial ℕ := 2*p+5
  refine ⟨Q,?_⟩
  intro B degree possible
  obtain ⟨s,C,shape,integral,cost,exactness,cap⟩ := optimizes B degree possible
  obtain ⟨t,D,budget,basis,reads⟩ := exists_shared_minus_of_binary_max_affine C 1 shape integral
  have size : t ≤ Q.eval B.card := by
    have gateCount := cost.gates
    simp only [Q,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat]
    omega
  refine ⟨t,D,size,basis,?_,?_⟩
  · intro w legal
    simpa only [reads w] using exactness w legal
  · simpa only [reads _] using cap

/-- Exact optimization on the half layer also admits the correct uniform
upper bound at the maximum input weight. -/
def TopCappedBalancedOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s≤p.eval B.card ∧ ScaledMaxPlus.SharedMinusUnit C ∧
      ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0 ∧
      ScaledMaxPlus.eval C (fun _ => 2) C.output ≤ 2*((B.image (fun t => t 0)).card:ℝ)

theorem np_subset_pPoly_iff_top_capped_balanced_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, TopCappedBalancedOptimizers p := by
  constructor
  · intro small
    obtain ⟨p,exactness⟩ :=
      exact_top_capped_shared_minus_optimizers_of_ksat3_in_PPoly (small L032.1)
    exact ⟨p,fun B _ _ _ degree possible => exactness B degree possible⟩
  · rintro ⟨p,optimized⟩
    apply np_subset_pPoly_iff_balanced_shared_minus_optimizers.mpr
    refine ⟨p,?_⟩
    intro B connected girth even degree possible
    obtain ⟨s,C,budget,shape,exactness,_⟩ := optimized B connected girth even degree possible
    exact ⟨s,C,0,budget,shape,by norm_num,exactness⟩

open ScaledMaxPlus in
/-- On a half-cover board the cap at the upper corner is attained exactly. -/
theorem top_capped_uniform_two_value_of_half {B : Finset Triple} {s q : ℕ}
    (C : ScaledMaxPlus.Circuit ↥B s) (half : B.card=2*q) (qPos : 0<q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (possible : Satisfiable (perfectCNF B))
    (exactness : ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0)
    (cap : ScaledMaxPlus.eval C (fun _ => 2) C.output ≤ 2*(q:ℝ)) :
    ScaledMaxPlus.eval C (fun _ => 2) C.output = 2*(q:ℝ) := by
  have rankExact : ExactRankOptimizer B q (fun w => ScaledMaxPlus.eval C w C.output) := by
    intro w rank
    obtain ⟨lower,b,fit,upper⟩ := exactness w ((rankInput_iff_balancedInput half w).mp rank)
    simp only [add_zero] at lower upper
    exact ⟨lower,b,fit,le_antisymm upper (lower b fit)⟩
  obtain ⟨b,fit⟩ := possible
  have lower := exact_rank_optimizer_uniform_lower C (by omega) banks rankExact b fit 2 (by norm_num)
  exact le_antisymm cap (by simpa only [mul_comm] using lower)

theorem p_ne_np_of_no_top_capped_balanced_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ TopCappedBalancedOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p,optimizes⟩ := np_subset_pPoly_iff_top_capped_balanced_optimizers.mp small
  exact absent p optimizes

end PEqualNP.ResolutionCover.RationalSimulation
