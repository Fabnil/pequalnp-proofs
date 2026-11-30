import BalancedMidpointScores
import EndpointCappedBalancedOptimizer
import ThresholdSwapAveraging

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open BalancedSlice (rankProbe weightedScore_rankProbe)
open PerfectCover (Triple perfectCNF)
open Polytope (selectedCoordinates weightedScore)
open scoped BigOperators

/-- The threshold is `q-r+1` shared rows with some perfect cover. The input
has weight `3/2` on the `q` marked rows and one on the other rows. -/
def MidpointCoverThreshold (B : Finset Triple) (q r : ℕ) (F : (↥B → ℝ) → ℝ) : Prop := by
  classical
  exact ∀ S : Finset ↥B, S.card = q → F (halfWeight (rankProbe S)) =
    if ∃ c : ↥B → Bool, Satisfies c (perfectCNF B) ∧
      q-r+1 ≤ (S ∩ selectedCoordinates c).card then 1 else 0

private theorem threshold_one_at_cover {B : Finset Triple} {q r : ℕ}
    {F : (↥B → ℝ) → ℝ} (threshold : MidpointCoverThreshold B q r F)
    (rPos : 0 < r) (room : r ≤ q) (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B))
    (count : (selectedCoordinates b).card = q) :
    F (halfWeight (rankProbe (selectedCoordinates b))) = 1 := by
  classical
  have witness : ∃ c : ↥B → Bool, Satisfies c (perfectCNF B) ∧
      q-r+1 ≤ (selectedCoordinates b ∩ selectedCoordinates c).card := by
    refine ⟨b,fit,?_⟩
    rw [Finset.inter_self, count]
    omega
  exact (threshold _ count).trans (by simp only [witness, ite_true])

private theorem swap_covers_fall_below {B : Finset Triple} {q r : ℕ}
    (b c : ↥B → Bool) (C J A : Finset ↥B) (source : C = selectedCoordinates b)
    (count : C.card = q) (countA : A.card = r) (countJ : J.card = r)
    (inner : A ⊆ C) (outer : J ⊆ Finset.univ \ C)
    (away : c ≠ b → 2*r ≤ (C \ selectedCoordinates c).card) :
    (((C \ A) ∪ J) ∩ selectedCoordinates c).card ≤ q-r := by
  classical
  by_cases same : c = b
  · subst c
    rw [← source]
    have sub : (((C \ A) ∪ J) ∩ C) ⊆ C \ A := by
      intro i member
      obtain ⟨inUnion,inC⟩ := Finset.mem_inter.mp member
      rcases Finset.mem_union.mp inUnion with old | new
      · exact old
      · exact ((Finset.mem_sdiff.mp (outer new)).2 inC).elim
    exact (Finset.card_le_card sub).trans (by rw [Finset.card_sdiff_of_subset inner,count,countA])
  · let K := selectedCoordinates c
    change (((C \ A) ∪ J) ∩ K).card ≤ q-r
    have cut : C \ (C ∩ K) = C \ K := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have sizes := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : C ∩ K ⊆ C)
    rw [cut, count] at sizes
    have far : 2*r ≤ (C \ K).card := away same
    have sub : (((C \ A) ∪ J) ∩ K) ⊆ (C ∩ K) ∪ J := by
      intro i member
      obtain ⟨inUnion,inK⟩ := Finset.mem_inter.mp member
      rcases Finset.mem_union.mp inUnion with old | new
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp old).1,inK⟩)
      · exact Finset.mem_union_right _ new
    have cap := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

/-- A threshold with isolated positive cover probes overshoots at the
uniform upper corner. Real constants and positive scales are allowed. -/
theorem midpoint_cover_threshold_upper_corner_lower {B : Finset Triple} {s q r : ℕ}
    (F : Circuit ↥B s) (half : B.card = 2*q) (rPos : 0 < r) (room : r ≤ q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) (count : (selectedCoordinates b).card = q)
    (away : ∀ c, Satisfies c (perfectCNF B) → c ≠ b →
      2*r ≤ (selectedCoordinates b \ selectedCoordinates c).card)
    (threshold : MidpointCoverThreshold B q r (fun w => eval F w F.output)) :
    1+(q:ℝ)/(r:ℝ) ≤ eval F (fun _ => 2) F.output := by
  classical
  let C := selectedCoordinates b
  let D := (Finset.univ : Finset ↥B) \ C
  have countD : D.card = q := by
    change (Finset.univ \ C).card = q
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_coe]
    change C.card = q at count
    omega
  have one : eval F (halfWeight (rankProbe C)) F.output = 1 :=
    threshold_one_at_cover threshold rPos room b fit count
  obtain ⟨z, feasible, hit⟩ := flow_attains F F.output (halfWeight (rankProbe C))
  rw [one] at hit
  let p : ↥B → ℝ := fun t => flowPoint F z (some t)
  let β := flowPoint F z none
  let mass := ∑ t, p t
  have compare (S : Finset ↥B) : affineEval (halfWeight (rankProbe S)) (flowPoint F z) =
      β+mass+(∑ t ∈ S, p t)/2 := by
    change β+weightedScore (halfWeight (rankProbe S)) p = _
    rw [weightedScore_halfWeight_eq, weightedScore_rankProbe]
    dsimp only [mass]
    ring
  rw [compare] at hit
  have swapped (A J : Finset ↥B) (inner : A ⊆ C) (outer : J ⊆ D)
      (countA : A.card = r) (countJ : J.card = r) :
      (2:ℝ) ≤ (∑ t ∈ A, p t) - ∑ t ∈ J, p t := by
    let S := (C \ A) ∪ J
    have disjoint : Disjoint (C \ A) J := Finset.disjoint_left.mpr (fun t old new =>
      (Finset.mem_sdiff.mp (outer new)).2 (Finset.mem_sdiff.mp old).1)
    have countS : S.card = q := by
      change ((C \ A) ∪ J).card = q
      rw [Finset.card_union_of_disjoint disjoint, Finset.card_sdiff_of_subset inner, countA, countJ]
      change C.card = q at count
      omega
    have zero : eval F (halfWeight (rankProbe S)) F.output = 0 := by
      have absent : ¬ ∃ c : ↥B → Bool, Satisfies c (perfectCNF B) ∧
          q-r+1 ≤ (S ∩ selectedCoordinates c).card := by
        rintro ⟨c, valid, large⟩
        have small := swap_covers_fall_below b c C J A rfl count countA countJ inner outer (away c valid)
        change (S ∩ selectedCoordinates c).card ≤ q-r at small
        omega
      exact (threshold S countS).trans (by simp only [absent, ite_false])
    have bounded := flow_sound F F.output z feasible (halfWeight (rankProbe S))
    rw [zero, compare] at bounded
    have split : (∑ t ∈ S, p t) + ∑ t ∈ A, p t = (∑ t ∈ C, p t) + ∑ t ∈ J, p t := by
      change (∑ t ∈ (C \ A) ∪ J, p t) + _ = _
      rw [Finset.sum_union disjoint]
      linarith only [Finset.sum_sdiff (f:=p) inner]
    linarith only [bounded, hit, split]
  have avg := threshold_swap_average C D count countD rPos room p swapped
  have rPositive : 0 < (r:ℝ) := by exact_mod_cast rPos
  have massGap : (2*(q:ℝ))/(r:ℝ) ≤ (∑ t ∈ C, p t) - ∑ t ∈ D, p t := by
    apply (div_le_iff₀ rPositive).mpr
    simpa only [mul_comm] using avg
  have outside : 0 ≤ ∑ t ∈ D, p t := Finset.sum_nonneg (fun t _ => flow_slopes_nonneg F F.output z feasible t)
  have partition : (∑ t ∈ D, p t) + ∑ t ∈ C, p t = mass := Finset.sum_sdiff (Finset.subset_univ C)
  have bound := flow_sound F F.output z feasible (fun _ => 2)
  change β+weightedScore (fun _ => 2) p ≤ _ at bound
  rw [weightedScore, ← Finset.mul_sum] at bound
  change β+2*mass ≤ _ at bound
  rw [mul_div_assoc] at massGap
  linarith only [outside, partition, bound, hit, massGap]

/-- Summing the individually exact Boolean thresholds incurs the harmonic
overshoot from every guaranteed swap distance, even if gates are shared. -/
theorem midpoint_cover_threshold_sum_upper_corner_lower {B : Finset Triple} {q D : ℕ}
    (half : B.card = 2*q) (room : D ≤ q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) (count : (selectedCoordinates b).card = q)
    (away : ∀ c, Satisfies c (perfectCNF B) → c ≠ b →
      2*D ≤ (selectedCoordinates b \ selectedCoordinates c).card)
    (s : Fin q → ℕ) (F : (i : Fin q) → Circuit ↥B (s i))
    (threshold : ∀ i, MidpointCoverThreshold B q (i.val+1) (fun w => eval (F i) w (F i).output)) :
    3*(q:ℝ)/2 + ((q:ℝ)*∑ i : Fin D, 1/((i.val+1:ℕ):ℝ))/2 ≤
      (q:ℝ) + (∑ i : Fin q, eval (F i) (fun _ => 2) (F i).output)/2 := by
  classical
  let bonus (i : Fin q) : ℝ := if i.val < D then (q:ℝ)/((i.val+1:ℕ):ℝ) else 0
  have pointwise (i : Fin q) : 1+bonus i ≤ eval (F i) (fun _ => 2) (F i).output := by
    have enough : i.val+1 ≤ q := i.isLt
    have pos : 0 < i.val+1 := by omega
    by_cases early : i.val < D
    · have stronger (c : ↥B → Bool) (valid : Satisfies c (perfectCNF B)) (different : c ≠ b) :
          2*(i.val+1) ≤ (selectedCoordinates b \ selectedCoordinates c).card := by
        have wide := away c valid different
        omega
      simpa only [bonus, early, ite_true] using
        midpoint_cover_threshold_upper_corner_lower (F i) half pos enough b fit count stronger (threshold i)
    · have cap (v : ↥B) : halfWeight (rankProbe (selectedCoordinates b)) v ≤ 2 := by
        by_cases marked : v ∈ selectedCoordinates b <;> norm_num [halfWeight,rankProbe,marked]
      have one := threshold_one_at_cover (threshold i) pos enough b fit count
      have monotone := eval_mono_inputs (F i) _ _ cap (F i).output
      rw [one] at monotone
      simpa [bonus, early] using monotone
  let e : Fin D ↪ Fin q := ⟨Fin.castLE room, fun _ _ same => Fin.ext (congrArg (fun i : Fin q => i.val) same)⟩
  have initialSegment : Finset.univ.filter (fun i : Fin q => i.val < D) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro small
      exact ⟨⟨i.val,small⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  have sumBonus : (∑ i : Fin q, bonus i) = (q:ℝ)*∑ i : Fin D, 1/((i.val+1:ℕ):ℝ) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun j : Fin q => j.val < D), (q:ℝ)/((i.val+1:ℕ):ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by
        rw [initialSegment, Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change (q:ℝ)/((i.val+1:ℕ):ℝ) = (q:ℝ)*(1/((i.val+1:ℕ):ℝ))
        simp only [div_eq_mul_inv, one_mul]
  have summed : (∑ i : Fin q, (1+bonus i)) ≤ ∑ i : Fin q, eval (F i) (fun _ => 2) (F i).output :=
    Finset.sum_le_sum (fun i _ => pointwise i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
    sumBonus] at summed
  linarith only [summed]

/-- The highest two thresholds already preclude exact upper-corner
calibration for their ordinary sum. -/
theorem two_isolated_thresholds_upper_corner_lower {B : Finset Triple} {q : ℕ}
    (half : B.card = 2*q) (room : 2 ≤ q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) (count : (selectedCoordinates b).card = q)
    (away : ∀ c, Satisfies c (perfectCNF B) → c ≠ b →
      4 ≤ (selectedCoordinates b \ selectedCoordinates c).card)
    (s : Fin q → ℕ) (F : (i : Fin q) → Circuit ↥B (s i))
    (threshold : ∀ i, MidpointCoverThreshold B q (i.val+1) (fun w => eval (F i) w (F i).output)) :
    9*(q:ℝ)/4 ≤ (q:ℝ) + (∑ i : Fin q, eval (F i) (fun _ => 2) (F i).output)/2 := by
  have bound := midpoint_cover_threshold_sum_upper_corner_lower half room b fit count (by simpa using away)
    s F threshold
  have harmonic : (∑ i : Fin 2, (1:ℝ)/((i.val+1:ℕ):ℝ)) = 3/2 := by norm_num [Fin.sum_univ_two]
  rw [harmonic] at bound
  linarith only [bound]

end PEqualNP.ResolutionCover.ScaledMaxPlus
