import RankAffineProximity

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple Label incident perfectCNF matchingFiber mem_matchingFiber perfect_iff_unique)
open Polytope (point selectedCoordinates weightedScore)
open ScaledMaxPlus (rank_probe_score_add_omissions)
open scoped BigOperators

variable {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}

/-- A row is heavy precisely when its weight is two. -/
noncomputable def coverHeavyRows (w : ↥B → ℝ) : Finset ↥B := by
  classical
  exact Finset.univ.filter (fun t => w t = 2)

@[simp] theorem mem_coverHeavyRows (t : ↥B) : t ∈ coverHeavyRows w ↔ w t = 2 := by
  classical
  simp [coverHeavyRows]

noncomputable def coverHeavyFlags (w : ↥B → ℝ) (t : ↥B) : Bool := by
  classical
  exact decide (w t = 2)

@[simp] theorem coverHeavyFlags_true (t : ↥B) : coverHeavyFlags w t = true ↔ w t = 2 := by
  classical
  simp [coverHeavyFlags]

@[simp] theorem selectedCoordinates_coverHeavyFlags (w : ↥B → ℝ) :
    selectedCoordinates (coverHeavyFlags w) = coverHeavyRows w := by
  ext t
  simp [selectedCoordinates]

theorem rankProbe_coverHeavyRows (binary : ∀ t, w t = 1 ∨ w t = 2) :
    rankProbe (coverHeavyRows w) = w := by
  funext t
  rcases binary t with one | two
  · norm_num [rankProbe,one]
  · norm_num [rankProbe,two]

@[simp] theorem coverHeavyRows_rankProbe (S : Finset ↥B) :
    coverHeavyRows (rankProbe S) = S := by
  ext t
  rw [mem_coverHeavyRows]
  by_cases member : t ∈ S <;> norm_num [rankProbe,member]

theorem card_coverHeavyRows (legal : RankInput B q w) : (coverHeavyRows w).card = q := by
  have sum := weightedScore_rankProbe (coverHeavyRows w) (fun _ => (1:ℝ))
  rw [rankProbe_coverHeavyRows legal.1] at sum
  simp only [weightedScore,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_one] at sum
  rw [legal.2,Nat.cast_add] at sum
  exact_mod_cast (add_left_cancel sum).symm

theorem point_coverHeavyFlags (legal : RankInput B q w) (t : ↥B) :
    point (coverHeavyFlags w) t = w t-1 := by
  classical
  rcases legal.1 t with value | value <;> norm_num [coverHeavyFlags,point,value]

theorem coverHeavyRows_hit_iff (p : Label) :
    (∃ t ∈ matchingFiber B p, w t = 2) ↔ ∃ t ∈ coverHeavyRows w, t.val p.1 = p.2 := by
  constructor <;> rintro ⟨t,first,second⟩
  · exact ⟨t,(mem_coverHeavyRows t).mpr second,mem_matchingFiber.mp first⟩
  · exact ⟨t,mem_matchingFiber.mpr second,(mem_coverHeavyRows t).mp first⟩

/-- With the prescribed rank, covering every label already forces exactly one
heavy row in each label fiber. -/
theorem coverHeavyFlags_satisfies_iff_hits
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w) :
    Satisfies (coverHeavyFlags w) (perfectCNF B) ↔
      ∀ (i : Fin 3) (j : ℕ), incident B (i,j) → ∃ t ∈ coverHeavyRows w, t.val i = j := by
  constructor
  · intro fit i j present
    obtain ⟨t,ht,_⟩ := (perfect_iff_unique _ _).mp fit i j present
    exact ⟨t,(mem_coverHeavyRows t).mpr ((coverHeavyFlags_true t).mp ht.2),ht.1⟩
  · intro hits
    apply (perfect_iff_unique _ _).mpr
    have image (i : Fin 3) : (coverHeavyRows w).image (fun t => t.val i) = B.image (fun t => t i) := by
      ext j
      rw [Finset.mem_image,Finset.mem_image]
      constructor
      · rintro ⟨t,_,hit⟩
        exact ⟨t.val,t.property,hit⟩
      · rintro ⟨t,mem,hit⟩
        exact hits i j ⟨t,mem,hit⟩
    have unique (i : Fin 3) : Set.InjOn (fun t : ↥B => t.val i) (↑(coverHeavyRows w) : Set ↥B) := by
      apply Finset.card_image_iff.mp
      rw [image,banks,card_coverHeavyRows legal]
    intro i j present
    obtain ⟨t,heavy,hit⟩ := hits i j present
    refine ⟨t,⟨hit,(coverHeavyFlags_true t).mpr ((mem_coverHeavyRows t).mp heavy)⟩,?_⟩
    intro u hu
    have heavyU : u ∈ coverHeavyRows w := (mem_coverHeavyRows u).mpr ((coverHeavyFlags_true u).mp hu.2)
    exact unique i heavyU heavy (hu.1.trans hit.symm)

/-- A cover reaching the peak uses the entire set of heavy rows. -/
theorem selectedCoordinates_eq_heavy_of_rank_peak
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) (peak : weightedScore w (point b) = 2*(q:ℝ)) :
    selectedCoordinates b = coverHeavyRows w := by
  classical
  have loss := rank_probe_score_add_omissions banks (coverHeavyRows w) b fit
  rw [rankProbe_coverHeavyRows legal.1,peak] at loss
  have zero : ((selectedCoordinates b \ coverHeavyRows w).card:ℝ) = 0 := by linarith only [loss]
  have empty : selectedCoordinates b \ coverHeavyRows w = ∅ := by
    apply Finset.card_eq_zero.mp
    exact_mod_cast zero
  have size : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
  apply Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp empty)
  rw [card_coverHeavyRows legal,size]

theorem rank_peak_heavy_flags
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w)
    (hits : ∀ (i : Fin 3) (j : ℕ), incident B (i,j) → ∃ t ∈ coverHeavyRows w, t.val i = j) :
    Satisfies (coverHeavyFlags w) (perfectCNF B) ∧
      weightedScore w (point (coverHeavyFlags w)) = 2*(q:ℝ) := by
  have fit := (coverHeavyFlags_satisfies_iff_hits banks legal).mpr hits
  have peak := (rank_cover_probe_value banks _ fit).2
  rw [selectedCoordinates_coverHeavyFlags,rankProbe_coverHeavyRows legal.1] at peak
  exact ⟨fit,peak⟩

/-- At a fixed rank the peak test is exactly the conjunction of label hits. -/
theorem rank_peak_hits_iff
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w) :
    (∀ (i : Fin 3) (j : ℕ), incident B (i,j) → ∃ t ∈ coverHeavyRows w, t.val i = j) ↔
      ∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ) := by
  constructor
  · intro hits
    exact ⟨coverHeavyFlags w,rank_peak_heavy_flags banks legal hits⟩
  · rintro ⟨b,fit,peak⟩ i j present
    obtain ⟨t,hit,_⟩ := (perfect_iff_unique _ _).mp fit i j present
    have selected : t ∈ selectedCoordinates b := by simp [selectedCoordinates,hit.2]
    exact ⟨t,selectedCoordinates_eq_heavy_of_rank_peak banks legal b fit peak ▸ selected,hit.1⟩

theorem rank_peak_cover_probe
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
    weightedScore w (point b) = 2*(q:ℝ) ↔ w = rankProbe (selectedCoordinates b) := by
  constructor
  · intro peak
    rw [selectedCoordinates_eq_heavy_of_rank_peak banks legal b fit peak]
    exact (rankProbe_coverHeavyRows legal.1).symm
  · intro probe
    rw [probe]
    exact (rank_cover_probe_value banks b fit).2

end PEqualNP.ResolutionCover.BalancedSlice
