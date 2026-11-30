import CoverPeakValue
import BalancedComplementReuse

namespace PEqualNP.ResolutionCover.CoverPeaks

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF perfect_iff_unique)
open BalancedSlice (RankInput rankProbe rankInput_rankProbe rank_cover_probe_value
  rank_peak_cover_probe)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators
open ScaledMaxPlus

private theorem swap_is_not_cover {B : Finset Triple} (b : ↥B → Bool)
    (fit : Satisfies b (perfectCNF B)) {i j : ↥B} (light : i ∉ selectedCoordinates b)
    (heavy : j ∈ selectedCoordinates b) (a : ↥B → Bool)
    (valid : Satisfies a (perfectCNF B)) :
    selectedCoordinates a ≠ insert i ((selectedCoordinates b).erase j) := by
  intro equal
  have different : i ≠ j := fun same => light (same.symm ▸ heavy)
  have differentRows : i.val ≠ j.val := fun same => different (Subtype.ext same)
  obtain ⟨k,missed⟩ : ∃ k, i.val k ≠ j.val k := by
    by_contra! same
    exact differentRows (funext same)
  have incident : PerfectCover.incident B (k,j.val k) := ⟨j.val,j.property,rfl⟩
  obtain ⟨t,ht,_⟩ := (perfect_iff_unique B a).mp valid k (j.val k) incident
  have selected : t ∈ selectedCoordinates a := by simp [selectedCoordinates,ht.2]
  rw [equal] at selected
  rcases Finset.mem_insert.mp selected with rfl | previous
  · exact missed ht.1
  · obtain ⟨u,_,unique⟩ := (perfect_iff_unique B b).mp fit k (j.val k) incident
    have selectedT : b t = true := by
      simpa only [selectedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]
        using (Finset.mem_erase.mp previous).2
    have selectedJ : b j = true := by
      simpa only [selectedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using heavy
    have same := (unique t ⟨ht.1,selectedT⟩).trans (unique j ⟨rfl,selectedJ⟩).symm
    exact (Finset.mem_erase.mp previous).1 same

/-- Swapping one row out of a cover gives optimum exactly one below the
cover peak. -/
theorem rank_cover_swap_optimum {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) {i j : ↥B}
    (light : i ∉ selectedCoordinates b) (heavy : j ∈ selectedCoordinates b) :
    let w := rankProbe (insert i ((selectedCoordinates b).erase j))
    RankInput B q w ∧
      (∀ a, Satisfies a (perfectCNF B) → weightedScore w (point a) ≤ 2*(q:ℝ)-1) ∧
      weightedScore w (point b) = 2*(q:ℝ)-1 := by
  classical
  let S := selectedCoordinates b
  let A := insert i (S.erase j)
  have card : S.card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
  have fresh : i ∉ S.erase j := fun h => light (Finset.mem_erase.mp h).2
  have sizeA : A.card = q := by
    change (insert i (S.erase j)).card = q
    rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_add_one heavy,card]
  refine ⟨rankInput_rankProbe A sizeA,?_,?_⟩
  · intro a valid
    have missing : 1 ≤ ((selectedCoordinates a) \ A).card := by
      by_contra! tiny
      have empty : (selectedCoordinates a) \ A = ∅ := Finset.card_eq_zero.mp (by omega)
      have contained := Finset.sdiff_eq_empty_iff_subset.mp empty
      have cardA : (selectedCoordinates a).card = q :=
        (card_selected_eq_of_perfect B a valid).trans (banks 0)
      have same := Finset.eq_of_subset_of_card_le contained (by rw [sizeA,cardA])
      exact swap_is_not_cover b fit light heavy a valid same
    have oneMissing : (1:ℝ) ≤ (((selectedCoordinates a) \ A).card:ℝ) := by
      exact_mod_cast missing
    have score := rank_probe_score_add_omissions banks A a valid
    linarith only [score,oneMissing]
  · have omitted : S \ A = {j} := by
      ext t
      simp only [A,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
      constructor
      · rintro ⟨chosen,missing⟩
        by_contra different
        exact missing (Or.inr ⟨different,chosen⟩)
      · intro sameRow
        subst t
        have distinct : j ≠ i := fun same => light (same ▸ heavy)
        exact ⟨heavy,by simp [distinct]⟩
    have score := rank_probe_score_add_omissions banks A b fit
    change weightedScore (rankProbe A) (point b) + ((S \ A).card:ℝ) = 2*(q:ℝ) at score
    rw [omitted,Finset.card_singleton,Nat.cast_one] at score
    linarith only [score]

private theorem weightedScore_point_nonnegative {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}
    (legal : RankInput B q w) (b : ↥B → Bool) : 0 ≤ weightedScore w (point b) := by
  unfold weightedScore
  refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ ?_
  · rcases legal.1 t with one | two
    · norm_num [one]
    · norm_num [two]
  · cases chosen : b t <;> simp [point,chosen]

/-- A procedure certifying the optimum's top value takes only linearly many
gates even with the global upper bound on its output. Its attaining flows use
the negative leaf quadratically often at every cover probe. -/
theorem exists_linear_rank_cover_peak_certificate {B : Finset Triple} {q : ℕ}
    (half : B.card = 2*q) (qPos : 0 < q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (possible : Satisfiable (perfectCNF B)) :
    ∃ (s : ℕ) (C : Circuit ↥B s), s ≤ 86*B.card+61 ∧ SharedMinusUnit C ∧
      RankCoverPeakCertificate B q (fun w => eval C w C.output) 0 ∧
      (∀ w, RankInput B q w →
        (¬ ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ)) →
          eval C w C.output = 0) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ 2 → eval C (fun _ => c) C.output ≤ (q:ℝ)*c) ∧
      ∀ b, Satisfies b (perfectCNF B) →
        ∃ g : Fin s, C.gates g = .constant (-1) ∧
          ∀ z : Flow s, Feasible C C.output z →
            affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
              eval C (rankProbe (selectedCoordinates b)) C.output →
            (B.card:ℝ)*((B.card:ℝ)-1) ≤ use z g := by
  classical
  obtain ⟨s,C,size,shape,compiles⟩ := exists_cover_peak_circuit B q half
  have peaking (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
      eval C (rankProbe (selectedCoordinates b)) C.output = 2*(q:ℝ) := by
    obtain ⟨legal,score⟩ := rank_cover_probe_value banks b fit
    rw [compiles,peakValue_eq_of_rank_hits banks legal]
    simp only [ite_eq_left (show ∃ a, Satisfies a (perfectCNF B) ∧
      weightedScore (rankProbe (selectedCoordinates b)) (point a) = 2*(q:ℝ) from ⟨b,fit,score⟩)]
  have zeroUnlessPeak (w : ↥B → ℝ) (legal : RankInput B q w)
      (under : ¬ ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ)) :
      eval C w C.output = 0 := by
    rw [compiles,peakValue_eq_of_rank_hits banks legal]
    simp [under]
  refine ⟨s,C,size,shape,⟨?_,?_⟩,zeroUnlessPeak,?_,?_⟩
  · intro w legal
    by_cases high : ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ)
    · obtain ⟨b,fit,score⟩ := high
      refine ⟨b,fit,?_⟩
      change eval C w C.output ≤ weightedScore w (point b)+0
      have probe := (rank_peak_cover_probe banks legal b fit).mp score
      rw [probe,peaking b fit,← probe,score,add_zero]
    · obtain ⟨b,fit⟩ := possible
      refine ⟨b,fit,?_⟩
      change eval C w C.output ≤ weightedScore w (point b)+0
      rw [zeroUnlessPeak w legal high,add_zero]
      exact weightedScore_point_nonnegative legal b
  · intro b fit
    change 2*(q:ℝ)-0 ≤ eval C (rankProbe (selectedCoordinates b)) C.output
    rw [peaking b fit,sub_zero]
  · intro c nonneg cap
    rw [compiles]
    exact peakValue_le_uniform banks qPos nonneg cap
  · intro b fit
    let S := selectedCoordinates b
    have card : S.card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
    have drop (i : ↥B) (light : i ∉ S) (j : ↥B) (heavy : j ∈ S) :
        eval C (rankProbe (insert i (S.erase j))) C.output ≤ 0 := by
      obtain ⟨legal,upper,_⟩ := rank_cover_swap_optimum banks b fit light heavy
      refine (zeroUnlessPeak _ legal ?_).le
      rintro ⟨a,valid,score⟩
      linarith only [upper a valid,score]
    have rowCount : q < B.card := by omega
    have useBound (z : Flow s) (legal : Feasible C C.output z)
        (attains : affineEval (rankProbe S) (flowPoint C z) = eval C (rankProbe S) C.output) :
        (B.card:ℝ)*((B.card:ℝ)-1) ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
      have bound := rank_probe_minus_use_of_swap_drop C shape S card rowCount (peaking b fit)
        drop z legal attains
      have rows : (B.card:ℝ) = 2*(q:ℝ) := by exact_mod_cast half
      rw [rows]
      simpa only [sub_zero,mul_sub,mul_one] using bound
    have present : ∃ g : Fin s, C.gates g = .constant (-1) := by
      by_contra! absent
      obtain ⟨z,legal,attains⟩ := flow_attains C C.output (rankProbe S)
      have positive : 0 < (B.card:ℝ)*((B.card:ℝ)-1) := by
        have twoRows : 2 ≤ B.card := by omega
        have rows : (2:ℝ) ≤ B.card := by exact_mod_cast twoRows
        exact mul_pos (by linarith) (by linarith)
      have bound := useBound z legal attains
      rw [tagged_minus_zero_of_absent C z absent] at bound
      exact (not_le_of_gt positive) bound
    obtain ⟨g,gate⟩ := present
    refine ⟨g,gate,?_⟩
    intro z legal attains
    rw [← tagged_minus_use C shape z g gate]
    exact useBound z legal attains

end PEqualNP.ResolutionCover.CoverPeaks
