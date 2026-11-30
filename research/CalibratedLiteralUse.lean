import BalancedComplementReuse
import CoverPeakSeparation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput rankProbe rankInput_rankProbe)
open CoverPeaks (rank_cover_swap_optimum)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

/-- An affine term in the positive and complemented literals of each rank input. -/
noncomputable def rankAffineLiteralTerm {B : Finset Triple} (bias : ℝ)
    (pos neg w : ↥B → ℝ) : ℝ :=
  bias + (∑ t, pos t*(w t-1)) + ∑ t, neg t*(2-w t)

noncomputable def rankLiteralTerm {B : Finset Triple} (bias : ℝ) (pos neg : ↥B → ℕ)
    (w : ↥B → ℝ) : ℝ :=
  rankAffineLiteralTerm bias (fun t => (pos t:ℝ)) (fun t => (neg t:ℝ)) w

private theorem rankAffineLiteralTerm_score {B : Finset Triple} (bias : ℝ)
    (pos neg w : ↥B → ℝ) :
    rankAffineLiteralTerm bias pos neg w =
      bias + (∑ t, (2*neg t-pos t)) + weightedScore w (fun t => pos t-neg t) := by
  unfold rankAffineLiteralTerm weightedScore
  have sum :
      (∑ t, pos t*(w t-1)) + (∑ t, neg t*(2-w t)) =
        (∑ t, (2*neg t-pos t)) + (∑ t, w t*(pos t-neg t)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  linarith only [sum]

/-- A calibrated affine term attaining an exact cover peak equals that cover's
score even when the two literal slopes are arbitrary nonnegative reals. -/
theorem calibrated_cover_affine_term_eq {B : Finset Triple} {q : ℕ}
    (half : B.card = 2*q) (qTwo : 2 ≤ q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B))
    (bias : ℝ) (pos neg : ↥B → ℝ)
    (posNonneg : ∀ t, 0 ≤ pos t) (negNonneg : ∀ t, 0 ≤ neg t)
    (upper : ∀ w, RankInput B q w → ∃ a, Satisfies a (perfectCNF B) ∧
      rankAffineLiteralTerm bias pos neg w ≤ weightedScore w (point a))
    (peak : rankAffineLiteralTerm bias pos neg (rankProbe (selectedCoordinates b)) = 2*(q:ℝ))
    (u : ℝ) (uGt : 2 < u) (negAtU : ↥B → ℝ)
    (negLower : ∀ i, 1+(q:ℝ)*(u-2) ≤ negAtU i)
    (cal : bias + (∑ t, pos t*(u-1)) + ∑ t, neg t*negAtU t ≤ (q:ℝ)*u) :
    neg = 0 ∧ pos = point b ∧ bias = (q:ℝ) := by
  classical
  let selected := selectedCoordinates b
  let outside := Finset.univ \ selected
  have size : selected.card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
  have outsideSize : outside.card = q := by
    change (Finset.univ \ selected).card = q
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected), Finset.card_univ,
      Fintype.card_coe, size, half]
    omega
  let w := rankProbe selected
  change rankAffineLiteralTerm bias pos neg w = 2*(q:ℝ) at peak
  have legal : RankInput B q w := rankInput_rankProbe selected size
  let P : ℝ := ∑ t, pos t
  let N : ℝ := ∑ t, neg t
  have posGrowth : (∑ t, pos t*(w t-1)) + (u-2)*P ≤ ∑ t, pos t*(u-1) := by
    change (∑ t, pos t*(w t-1)) + (u-2)*(∑ t, pos t) ≤ _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have capped : w t ≤ 2 := by rcases legal.1 t with h | h <;> norm_num [h]
    calc
      _ = pos t*(w t-1+(u-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [capped]) (posNonneg t)
  have negGrowth : (∑ t, neg t*(2-w t)) + (q:ℝ)*(u-2)*N ≤ ∑ t, neg t*negAtU t := by
    change (∑ t, neg t*(2-w t)) + (q:ℝ)*(u-2)*(∑ t, neg t) ≤ _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have bounded : 1 ≤ w t := by rcases legal.1 t with h | h <;> norm_num [h]
    calc
      _ = neg t*(2-w t+(q:ℝ)*(u-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [bounded, negLower t])
        (negNonneg t)
  have atPeak : bias + (∑ t, pos t*(w t-1)) + ∑ t, neg t*(2-w t) = 2*(q:ℝ) := peak
  have growth : (u-2)*(P+(q:ℝ)*N) ≤ (u-2)*(q:ℝ) := by
    linarith only [atPeak, posGrowth, negGrowth, cal]
  have mass : P+(q:ℝ)*N ≤ (q:ℝ) := le_of_mul_le_mul_left growth (sub_pos.mpr uGt)
  let slope (t : ↥B) := pos t-neg t
  have swap (i : ↥B) (light : i ∈ outside) (j : ↥B) (heavy : j ∈ selected) :
      slope i+1 ≤ slope j := by
    have iOff : i ∉ selected := (Finset.mem_sdiff.mp light).2
    let v := rankProbe (insert i (selected.erase j))
    obtain ⟨swapLegal, swapUpper, _⟩ := rank_cover_swap_optimum banks b fit iOff heavy
    obtain ⟨a, valid, bound⟩ := upper v swapLegal
    have capped : rankAffineLiteralTerm bias pos neg v ≤ 2*(q:ℝ)-1 :=
      bound.trans (swapUpper a valid)
    have changed : rankAffineLiteralTerm bias pos neg v =
        rankAffineLiteralTerm bias pos neg w + slope i-slope j := by
      simp only [rankAffineLiteralTerm_score, w, v, slope]
      rw [rank_probe_score_swap selected (fun t => pos t-neg t) iOff heavy]
      ring
    linarith only [capped, changed, peak]
  have eachLight (i : ↥B) (light : i ∈ outside) :
      (q:ℝ)*(slope i+1) ≤ ∑ j ∈ selected, slope j := calc
    _ = ∑ _ ∈ selected, (slope i+1) := by
      simp [size, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun j heavy => swap i light j heavy)
  have square : (q:ℝ)*((∑ i ∈ outside, slope i)+(q:ℝ)) ≤
      (q:ℝ)*(∑ j ∈ selected, slope j) := calc
    _ = ∑ i ∈ outside, (q:ℝ)*(slope i+1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [outsideSize]
    _ ≤ ∑ _ ∈ outside, ∑ j ∈ selected, slope j :=
      Finset.sum_le_sum eachLight
    _ = _ := by simp [outsideSize, nsmul_eq_mul]
  have qPos : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have spread := le_of_mul_le_mul_left square qPos
  simp only [slope, Finset.sum_sub_distrib] at spread
  have posSplit : (∑ t ∈ outside, pos t)+(∑ t ∈ selected, pos t) = P :=
    Finset.sum_sdiff (Finset.subset_univ selected)
  have negSplit : (∑ t ∈ outside, neg t)+(∑ t ∈ selected, neg t) = N :=
    Finset.sum_sdiff (Finset.subset_univ selected)
  have outsideNonneg : 0 ≤ ∑ t ∈ outside, pos t := Finset.sum_nonneg fun t _ => posNonneg t
  have selectedNonneg : 0 ≤ ∑ t ∈ selected, neg t := Finset.sum_nonneg fun t _ => negNonneg t
  have pairMass : (q:ℝ)+2*(∑ t ∈ outside, pos t)+2*(∑ t ∈ selected, neg t) ≤ P+N := by
    linarith only [spread, posSplit, negSplit]
  have excess : ((q:ℝ)-1)*N ≤ 0 := by linarith only [pairMass, mass, outsideNonneg, selectedNonneg]
  have qGt : 1 < (q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have nNonneg : 0 ≤ N := Finset.sum_nonneg fun t _ => negNonneg t
  have nZero : N = 0 := le_antisymm
    (le_of_mul_le_mul_left (by simpa only [mul_zero] using excess) (sub_pos.mpr qGt)) nNonneg
  have negZero (t : ↥B) : neg t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => negNonneg t)).mp nZero t (Finset.mem_univ t)
  have posMass : P ≤ (q:ℝ) := by
    simpa only [nZero, mul_zero, add_zero] using mass
  have outsideZero : (∑ t ∈ outside, pos t) = 0 := by
    linarith only [pairMass, posMass, nZero, outsideNonneg, selectedNonneg]
  have posOff (t : ↥B) (absent : t ∉ selected) : pos t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => posNonneg t)).mp outsideZero t
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, absent⟩)
  have selectedTotal : (∑ t ∈ selected, pos t) = (q:ℝ) := by
    linarith only [pairMass, posMass, nZero, outsideZero, posSplit, selectedNonneg]
  obtain ⟨i, light⟩ : outside.Nonempty :=
    Finset.card_pos.mp (by rw [outsideSize]; omega)
  have posLower (t : ↥B) (heavy : t ∈ selected) : 1 ≤ pos t := by
    have iOff : i ∉ selected := (Finset.mem_sdiff.mp light).2
    simpa only [slope, negZero, posOff i iOff, sub_zero, zero_add] using swap i light t heavy
  have selectedDiff : (∑ t ∈ selected, (pos t-1)) = 0 := by
    rw [Finset.sum_sub_distrib, selectedTotal]
    simp [size]
  have posOn (t : ↥B) (heavy : t ∈ selected) : pos t = 1 := by
    apply sub_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j h => sub_nonneg.mpr (posLower j h))).mp
      selectedDiff t heavy
  have posPoint : pos = point b := by
    funext t
    have pointAt : point b t = if t ∈ selected then 1 else 0 := by
      cases h : b t <;> simp [point, selected, selectedCoordinates, h]
    rw [pointAt]
    by_cases h : t ∈ selected
    · simpa only [ite_eq_left h] using posOn t h
    · simpa only [ite_eq_right h] using posOff t h
  have selectedScore : (∑ t, pos t*(w t-1)) = (q:ℝ) := calc
    _ = ∑ t, if t ∈ selected then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t ∈ selected
      · norm_num [w, rankProbe, h, posOn t h]
      · simp [h, posOff t h]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_univ_mem]; simp [size]
  have biasSize : bias = (q:ℝ) := by
    simp only [negZero, zero_mul, Finset.sum_const_zero, add_zero, selectedScore] at atPeak
    linarith only [atPeak]
  exact ⟨funext negZero, posPoint, biasSize⟩

theorem calibrated_cover_term_no_negative_literals {B : Finset Triple} {q : ℕ}
    (half : B.card = 2*q) (qTwo : 2 ≤ q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B))
    (bias : ℝ) (pos neg : ↥B → ℕ)
    (upper : ∀ w, RankInput B q w → ∃ a, Satisfies a (perfectCNF B) ∧
      rankLiteralTerm bias pos neg w ≤ weightedScore w (point a))
    (peak : rankLiteralTerm bias pos neg (rankProbe (selectedCoordinates b)) = 2*(q:ℝ))
    (u : ℝ) (uGt : 2 < u) (negAtU : ↥B → ℝ)
    (negLower : ∀ i, 1+(q:ℝ)*(u-2) ≤ negAtU i)
    (cal : bias + (∑ t, (pos t:ℝ)*(u-1)) + ∑ t, (neg t:ℝ)*negAtU t ≤ (q:ℝ)*u) :
    (∑ t, neg t) = 0 := by
  obtain ⟨negZero, _, _⟩ := calibrated_cover_affine_term_eq half qTwo banks b fit bias
    (fun t => (pos t:ℝ)) (fun t => (neg t:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) upper peak u uGt negAtU negLower cal
  have zero (t : ↥B) : neg t = 0 := by
    have h : (neg t:ℝ) = 0 := congrFun negZero t
    exact_mod_cast h
  simp [zero]

end PEqualNP.ResolutionCover.ScaledMaxPlus
