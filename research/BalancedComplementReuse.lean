import MinusProbeWitnesses

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PerfectCover (Triple)
open BalancedSlice (RankInput rankProbe rankInput_rankProbe weightedScore_rankProbe)
open Polytope (weightedScore)
open scoped BigOperators

theorem rank_probe_score_swap {B : Finset Triple} (S : Finset ↥B) (p : ↥B → ℝ)
    {i j : ↥B} (light : i ∉ S) (heavy : j ∈ S) :
    weightedScore (rankProbe (insert i (S.erase j))) p =
      weightedScore (rankProbe S) p + p i - p j := by
  have fresh : i ∉ S.erase j := fun h => light (Finset.mem_erase.mp h).2
  simp only [weightedScore_rankProbe, Finset.sum_insert fresh]
  linarith only [Finset.sum_erase_add S p heavy]

private theorem plus_tag_nonnegative {V : Type} {s : ℕ} (C : Circuit V s) (z : Flow s)
    (feasible : Feasible C C.output z) :
    0 ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr true) := by
  simp only [NewtonFlow.flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C C.output z feasible g).1 ?_
  cases gate : (taggedMinusCircuit C).gates g <;>
    simp [NewtonFlow.Circuit.leafExponent, NewtonFlow.Circuit.exponent, gate]

/-- Computing a complemented input on a rank layer forces linear reuse of the
negative leaf at every attaining flow on a probe where the input is one. -/
theorem balanced_complement_minus_use {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (i : ↥B)
    (computes : ∀ u, RankInput B q u → eval C u C.output = 2-u i)
    (w : ↥B → ℝ) (legal : RankInput B q w) (light : w i=1)
    (z : Flow s) (feasible : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output) :
    2*(q:ℝ)-1 ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  classical
  let S : Finset ↥B := Finset.univ.filter fun j => w j=2
  have isProbe : w = rankProbe S := by
    funext j
    rcases legal.1 j with one | two
    · norm_num [rankProbe, S, one]
    · simp [rankProbe, S, two]
  have rankCount : RankInput B S.card w := by
    rw [isProbe]
    exact rankInput_rankProbe S rfl
  have size : S.card=q := by
    have same := rankCount.2.symm.trans legal.2
    have natSame : B.card+S.card=B.card+q := by exact_mod_cast same
    omega
  have iOff : i ∉ S := by norm_num [S, light]
  let p : ↥B → ℝ := fun j => flowPoint C z (some j)
  have nonnegative (j) : 0 ≤ p j := flow_slopes_nonneg C C.output z feasible j
  have original : flowPoint C z none + weightedScore w p = (2:ℝ)-1 := by
    rw [computes w legal, light] at attains
    exact attains
  have heavySlope (j : ↥B) (marked : j ∈ S) : 1 ≤ p j := by
    let T := insert i (S.erase j)
    have iErased : i ∉ S.erase j := fun h => iOff (Finset.mem_erase.mp h).2
    have sameSize : T.card=q := by
      change (insert i (S.erase j)).card=q
      rw [Finset.card_insert_of_notMem iErased]
      exact (Finset.card_erase_add_one marked).trans size
    have inputTwo : rankProbe T i = 2 := by simp [rankProbe,T]
    have swapLegal := rankInput_rankProbe T sameSize
    have swap := flow_sound C C.output z feasible (rankProbe T)
    rw [computes _ swapLegal, inputTwo] at swap
    change flowPoint C z none + weightedScore (rankProbe T) p ≤ (2:ℝ)-2 at swap
    have scoreChanged : weightedScore (rankProbe T) p = weightedScore w p + p i - p j := by
      rw [isProbe]
      exact rank_probe_score_swap S p iOff marked
    linarith only [original, swap, scoreChanged, nonnegative i]
  have scoreLower : 2*(q:ℝ) ≤ weightedScore w p := calc
    _ = ∑ _ ∈ S, (2:ℝ) := by simp [size, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ S, w j*p j := by
      apply Finset.sum_le_sum
      intro j hj
      have value : w j=2 := (Finset.mem_filter.mp hj).2
      rw [value]
      linarith only [heavySlope j hj]
    _ ≤ _ := by
      unfold weightedScore
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (by rcases legal.1 j with value | value <;> norm_num [value]) (nonnegative j))
  have sign := tagged_bias C shape z
  have plus := plus_tag_nonnegative C z feasible
  change 2*(q:ℝ)-1 ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false)
  linarith only [original, scoreLower, sign, plus]

/-- The same bound holds below unit error, since the circuit and its target
take integer values on every legal probe. -/
theorem balanced_complement_minus_use_of_error_lt_one {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (i : ↥B) {ε : ℝ} (small : ε < 1)
    (approx : ∀ u, RankInput B q u → |eval C u C.output - (2-u i)| ≤ ε)
    (w : ↥B → ℝ) (legal : RankInput B q w) (light : w i=1)
    (z : Flow s) (feasible : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output) :
    2*(q:ℝ)-1 ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  have constants (g : Fin s) (c : ℝ) (gate : C.gates g = .constant c) : ∃ k : ℤ, c=(k:ℝ) := by
    have basis := shape.basis g
    rw [gate] at basis
    change c=0 ∨ c=1 ∨ c= -1 at basis
    rcases basis with rfl | rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  have computes (u : ↥B → ℝ) (rank : RankInput B q u) : eval C u C.output = 2-u i := by
    have weights (j : ↥B) : ∃ k : ℤ, u j=(k:ℝ) := by
      rcases rank.1 j with one | two
      · exact ⟨1,by simpa using one⟩
      · exact ⟨2,by simpa using two⟩
    obtain ⟨v,hv⟩ := eval_integral_of_natural_scales C shape.naturalScales constants C.output u weights
    obtain ⟨j,hj⟩ := weights i
    have target : 2-u i = ((2-j:ℤ):ℝ) := by rw [hj,Int.cast_sub]; norm_num
    have close := approx u rank
    rw [hv, target] at close
    have realBounds := abs_lt.mp (close.trans_lt small)
    have first : -1 < v-(2-j) := by exact_mod_cast realBounds.1
    have last : v-(2-j) < 1 := by exact_mod_cast realBounds.2
    have same : v=2-j := by omega
    rw [hv,target,same]
  exact balanced_complement_minus_use C shape i computes w legal light z feasible attains

/-- A uniform drop across single swaps at a half-layer probe forces a large
negative intercept, even for a fractional attaining flow. -/
theorem rank_probe_minus_use_of_swap_drop {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (S : Finset ↥B)
    (size : S.card = q) (room : q < B.card) {A D : ℝ}
    (peak : eval C (rankProbe S) C.output = A)
    (drop : ∀ i, i ∉ S → ∀ j, j ∈ S → eval C (rankProbe (insert i (S.erase j))) C.output ≤ D)
    (z : Flow s) (feasible : Feasible C C.output z)
    (attains : affineEval (rankProbe S) (flowPoint C z) = eval C (rankProbe S) C.output) :
    2*(q:ℝ)*(A-D)-A ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  classical
  have short : S.card < (Finset.univ : Finset ↥B).card := by
    simpa only [size,Finset.card_univ,Fintype.card_coe] using room
  obtain ⟨i,_,light⟩ := Finset.exists_mem_notMem_of_card_lt_card short
  let p : ↥B → ℝ := fun j => flowPoint C z (some j)
  have nonnegative (j) : 0 ≤ p j := flow_slopes_nonneg C C.output z feasible j
  have original : flowPoint C z none + weightedScore (rankProbe S) p = A := attains.trans peak
  have heavySlope (j : ↥B) (heavy : j ∈ S) : A-D ≤ p j := by
    have swapped := (flow_sound C C.output z feasible (rankProbe (insert i (S.erase j)))).trans
      (drop i light j heavy)
    change flowPoint C z none + weightedScore (rankProbe (insert i (S.erase j))) p ≤ D at swapped
    rw [rank_probe_score_swap S p light heavy] at swapped
    linarith only [original,swapped,nonnegative i]
  have scoreLower : 2*(q:ℝ)*(A-D) ≤ weightedScore (rankProbe S) p := calc
    _ = ∑ _ ∈ S, (2*(A-D):ℝ) := by
      simp only [Finset.sum_const,size,nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ S, rankProbe S j * p j := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [rankProbe,ite_eq_left hj]
      linarith only [heavySlope j hj]
    _ ≤ _ := by
      unfold weightedScore
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (by by_cases hj : j ∈ S <;> norm_num [rankProbe,hj])
          (nonnegative j))
  have sign := tagged_bias C shape z
  have plus := plus_tag_nonnegative C z feasible
  change 2*(q:ℝ)*(A-D)-A ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false)
  linarith only [original,scoreLower,sign,plus]

end PEqualNP.ResolutionCover.ScaledMaxPlus
