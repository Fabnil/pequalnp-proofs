import BalancedComplementReuse
import CoverPeakSeparation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput ExactRankOptimizer rankProbe rankInput_rankProbe rank_cover_probe)
open CoverPeaks (rank_cover_swap_optimum)
open Polytope (selectedCoordinates weightedScore)
open scoped BigOperators

/-- An attaining flow on the rank probe has a slope of at least the swap drop
at every marked coordinate. These slopes contribute at a uniform larger input. -/
theorem rank_probe_uniform_growth_of_swap {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (S : Finset ↥B) (size : S.card = q) (i : ↥B) (light : i ∉ S)
    {A D u : ℝ} (peak : eval C (rankProbe S) C.output = A)
    (drop : ∀ j ∈ S, eval C (rankProbe (insert i (S.erase j))) C.output ≤ D)
    (uGe : 2 ≤ u) :
    A + (q:ℝ)*(u-2)*(A-D) ≤ eval C (fun _ => u) C.output := by
  obtain ⟨z, feasible, attains⟩ := flow_attains C C.output (rankProbe S)
  let p : ↥B → ℝ := fun j => flowPoint C z (some j)
  have nonnegative (j : ↥B) : 0 ≤ p j := flow_slopes_nonneg C C.output z feasible j
  have original : flowPoint C z none + weightedScore (rankProbe S) p = A := attains.trans peak
  have heavySlope (j : ↥B) (heavy : j ∈ S) : A-D ≤ p j := by
    have swapped := (flow_sound C C.output z feasible (rankProbe (insert i (S.erase j)))).trans
      (drop j heavy)
    change flowPoint C z none + weightedScore (rankProbe (insert i (S.erase j))) p ≤ D at swapped
    rw [rank_probe_score_swap S p light heavy] at swapped
    linarith only [original, swapped, nonnegative i]
  have differences :
      weightedScore (fun _ => u) p - weightedScore (rankProbe S) p =
        ∑ j, (u-rankProbe S j)*p j := by
    simp only [weightedScore, sub_mul, Finset.sum_sub_distrib]
  have growth : (q:ℝ)*(u-2)*(A-D) ≤ ∑ j, (u-rankProbe S j)*p j := calc
    _ = ∑ _ ∈ S, (u-2)*(A-D) := by
      simp only [Finset.sum_const, size, nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ S, (u-rankProbe S j)*p j := by
      refine Finset.sum_le_sum fun j heavy => ?_
      rw [rankProbe, ite_eq_left heavy]
      exact mul_le_mul_of_nonneg_left (heavySlope j heavy) (sub_nonneg.mpr uGe)
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
      have below : rankProbe S j ≤ 2 := by
        by_cases heavy : j ∈ S <;> norm_num [rankProbe, heavy]
      exact mul_nonneg (sub_nonneg.mpr (below.trans uGe)) (nonnegative j)
  have cap := flow_sound C C.output z feasible (fun _ => u)
  change flowPoint C z none + weightedScore (fun _ => u) p ≤ _ at cap
  linarith only [cap, original, differences, growth]

/-- A circuit that gives the complemented literal on the rank layer must
grow by at least q units of slope beyond the uniform weight-two input. -/
theorem balanced_complement_uniform_growth {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (i : ↥B)
    (computes : ∀ w, RankInput B q w → eval C w C.output = 2-w i)
    (w : ↥B → ℝ) (legal : RankInput B q w) (light : w i = 1)
    (u : ℝ) (uGe : 2 ≤ u) :
    1+(q:ℝ)*(u-2) ≤ eval C (fun _ => u) C.output := by
  classical
  let S : Finset ↥B := Finset.univ.filter fun j => w j = 2
  have isProbe : w = rankProbe S := by
    funext j
    rcases legal.1 j with one | two
    · norm_num [rankProbe, S, one]
    · simp [rankProbe, S, two]
  have rankCount : RankInput B S.card w := by
    rw [isProbe]
    exact rankInput_rankProbe S rfl
  have size : S.card = q := by
    have same := rankCount.2.symm.trans legal.2
    have natSame : B.card+S.card = B.card+q := by exact_mod_cast same
    omega
  have iOff : i ∉ S := by norm_num [S, light]
  have peak : eval C (rankProbe S) C.output = 1 := by
    rw [← isProbe, computes _ legal, light]
    norm_num
  have drop (j : ↥B) (heavy : j ∈ S) :
      eval C (rankProbe (insert i (S.erase j))) C.output ≤ 0 := by
    have fresh : i ∉ S.erase j := fun h => iOff (Finset.mem_erase.mp h).2
    have sameSize : (insert i (S.erase j)).card = q := by
      rw [Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one heavy, size]
    rw [computes _ (rankInput_rankProbe _ sameSize)]
    simp [rankProbe]
  simpa only [sub_zero, mul_one] using rank_probe_uniform_growth_of_swap C S size i iOff peak drop uGe

theorem balanced_complement_uniform_growth_of_rank_room {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (i : ↥B) (room : q < B.card)
    (computes : ∀ w, RankInput B q w → eval C w C.output = 2-w i)
    (u : ℝ) (uGe : 2 ≤ u) :
    1+(q:ℝ)*(u-2) ≤ eval C (fun _ => u) C.output := by
  classical
  have enough : q ≤ ((Finset.univ : Finset ↥B).erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨S, subs, size⟩ := Finset.exists_subset_card_eq enough
  have iOff : i ∉ S := fun hi => Finset.notMem_erase i _ (subs hi)
  exact balanced_complement_uniform_growth C i computes (rankProbe S) (rankInput_rankProbe S size)
    (by simp [rankProbe, iOff]) u uGe

/-- The attainable uniform calibration value of a true rank optimizer is at
least the common cover score. -/
theorem exact_rank_optimizer_uniform_lower {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (room : q < B.card)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output))
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) (u : ℝ) (uGe : 2 ≤ u) :
    (q:ℝ)*u ≤ eval C (fun _ => u) C.output := by
  classical
  let S := selectedCoordinates b
  have size : S.card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
  have short : S.card < (Finset.univ : Finset ↥B).card := by
    simpa only [size, Finset.card_univ, Fintype.card_coe] using room
  obtain ⟨i, _, light⟩ := Finset.exists_mem_notMem_of_card_lt_card short
  have peak : eval C (rankProbe S) C.output = 2*(q:ℝ) :=
    (rank_cover_probe exactness banks b fit).2
  have drop (j : ↥B) (heavy : j ∈ S) :
      eval C (rankProbe (insert i (S.erase j))) C.output ≤ 2*(q:ℝ)-1 := by
    obtain ⟨legal, upper, _⟩ := rank_cover_swap_optimum banks b fit light heavy
    obtain ⟨a, valid, attained⟩ := (exactness _ legal).2
    exact attained.le.trans (upper a valid)
  have bound := rank_probe_uniform_growth_of_swap C S size i light peak drop uGe
  have growth : 2*(q:ℝ)+(q:ℝ)*(u-2)*(2*(q:ℝ)-(2*(q:ℝ)-1)) = (q:ℝ)*u := by ring
  rwa [growth] at bound

end PEqualNP.ResolutionCover.ScaledMaxPlus
