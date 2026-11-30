import BinaryCoverSlopes

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore matchingPolytope satPoints)
open scoped BigOperators

private theorem rank_cover_score_is_nat {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}
    (legal : RankInput B q w) (b : ↥B → Bool) :
    ∃ j : ℕ, weightedScore w (point b) = (j:ℝ) := by
  classical
  have weights (t : ↥B) : ∃ k : ℕ, w t = (k:ℝ) := by
    rcases legal.1 t with one | two
    · exact ⟨1,by simpa using one⟩
    · exact ⟨2,by simpa using two⟩
  choose a ha using weights
  refine ⟨∑ t, a t*(if b t then 1 else 0),?_⟩
  rw [Nat.cast_sum]
  unfold weightedScore
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ha t,Nat.cast_mul]
  cases ht : b t <;> simp [point,ht]

private theorem oddComplement_score_floor {B : Finset Triple} {q : ℕ}
    (half : B.card = 2*q) (odd : Odd q) {w : ↥B → ℝ} (legal : RankInput B q w)
    (left right : ↥B → Bool) (opposes : ∀ t, right t = !left t) :
    (3*(q:ℝ)+1)/2 ≤ max (weightedScore w (point left)) (weightedScore w (point right)) := by
  obtain ⟨m,ml⟩ := rank_cover_score_is_nat legal left
  obtain ⟨n,nr⟩ := rank_cover_score_is_nat legal right
  have total : weightedScore w (point left) + weightedScore w (point right) = 3*(q:ℝ) := by
    unfold weightedScore
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ t, w t := by
        apply Finset.sum_congr rfl
        intro t _
        cases ht : left t <;> simp [point,opposes,ht]
      _ = _ := by
        rw [legal.2,half]
        push_cast
        ring
  have tally : m+n = 3*q := by
    rw [ml,nr] at total
    exact_mod_cast total
  have integral : 3*q+1 ≤ 2*max m n := by
    obtain ⟨d,hd⟩ := odd
    have lm := le_max_left m n
    have ln := le_max_right m n
    omega
  have casted : 3*(q:ℝ)+1 ≤ 2*((max m n : ℕ):ℝ) := by exact_mod_cast integral
  rw [Nat.cast_max,← ml,← nr] at casted
  linarith only [casted]

private noncomputable def halfPerturbSlope {V : Type} (u v t : V) : ℝ := by
  classical
  exact (1+(if t=u then 1 else 0)-(if t=v then 1 else 0))/2

private theorem score_halfPerturbSlope {V : Type} [Fintype V] (u v : V) (w : V → ℝ) :
    weightedScore w (halfPerturbSlope u v) = ((∑ t, w t)+w u-w v)/2 := by
  classical
  have expand (t : V) : w t*halfPerturbSlope u v t =
      (w t+(if t=u then w t else 0)-(if t=v then w t else 0))/2 := by
    unfold halfPerturbSlope
    split_ifs <;> ring
  simp only [weightedScore,expand,div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Rank tests permit a nonnegative fractional slope of full cover mass lying
outside the matching polytope, even with a zero intercept. -/
theorem exists_fractional_slope_outside_of_odd_complement (B : Finset Triple) (q : ℕ)
    (half : B.card = 2*q) (odd : Odd q) (left right : ↥B → Bool)
    (leftFit : Satisfies left (perfectCNF B)) (rightFit : Satisfies right (perfectCNF B))
    (opposes : ∀ t, right t = !left t) (u v : ↥B) (different : u ≠ v)
    (tied : ∀ b, Satisfies b (perfectCNF B) → b u = b v) :
    ∃ x : ↥B → ℝ, (∀ t, 0 ≤ x t) ∧ (∑ t, x t) = (q:ℝ) ∧
      x ∉ matchingPolytope B ∧
      ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧
        weightedScore w x ≤ weightedScore w (point b) := by
  classical
  let x := halfPerturbSlope u v
  refine ⟨x,?_,?_,?_,?_⟩
  · intro t
    change 0 ≤ halfPerturbSlope u v t
    unfold halfPerturbSlope
    split_ifs <;> norm_num
  · have mass := score_halfPerturbSlope u v (fun _ : ↥B => (1:ℝ))
    simp only [weightedScore,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_one,half] at mass
    change (∑ t, halfPerturbSlope u v t) = (q:ℝ)
    rw [mass]
    push_cast
    ring
  · let difference : (↥B → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj u : (↥B → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj v
    have convex : Convex ℝ {y : ↥B → ℝ | difference y = 0} := by
      simpa only [Set.preimage_singleton] using (convex_singleton (0:ℝ)).linear_preimage difference
    have points : satPoints (perfectCNF B) ⊆ {y : ↥B → ℝ | difference y = 0} := by
      rintro _ ⟨b,fit,rfl⟩
      change point b u - point b v = 0
      simp [point,tied b fit]
    intro member
    have fixed := convexHull_min points convex member
    change x u - x v = 0 at fixed
    norm_num [x,halfPerturbSlope,different,different.symm] at fixed
  · intro w legal
    have diff : w u - w v ≤ 1 := by
      rcases legal.1 u with hu | hu <;> rcases legal.1 v with hv | hv <;> norm_num [hu,hv]
    have total : (∑ t, w t) = 3*(q:ℝ) := by
      rw [legal.2,half]
      push_cast
      ring
    have upper : weightedScore w x ≤ max (weightedScore w (point left))
        (weightedScore w (point right)) := by
      change weightedScore w (halfPerturbSlope u v) ≤ _
      rw [score_halfPerturbSlope,total]
      linarith only [diff,oddComplement_score_floor half odd legal left right opposes]
    by_cases first : weightedScore w (point right) ≤ weightedScore w (point left)
    · exact ⟨left,leftFit,by simpa only [max_eq_left first] using upper⟩
    · exact ⟨right,rightFit,by simpa only [max_eq_right (le_of_not_ge first)] using upper⟩

end PEqualNP.ResolutionCover.BalancedSlice
