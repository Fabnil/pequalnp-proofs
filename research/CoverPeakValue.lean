import CoverPeakCircuit
import CoverPeakCombinatorics

namespace PEqualNP.ResolutionCover.CoverPeaks

open PEqualNP.ProofComplexity (Satisfies)
open BalancedSlice (RankInput coverHeavyRows mem_coverHeavyRows rank_peak_hits_iff)
open PerfectCover (Triple incident perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators Classical

private theorem foldMax_le {V : Type} (w : V → ℝ) (rows : List V) {cap : ℝ}
    (nonnegative : 0 ≤ cap) (bound : ∀ t ∈ rows, w t ≤ cap) :
    rows.foldr (fun t acc => max (w t) acc) 0 ≤ cap := by
  induction rows with
  | nil => exact nonnegative
  | cons u rows ih =>
    rw [List.foldr_cons,max_le_iff]
    exact ⟨bound u List.mem_cons_self,ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))⟩

private theorem weight_le_foldMax {V : Type} (w : V → ℝ) (rows : List V)
    (t : V) (member : t ∈ rows) : w t ≤ rows.foldr (fun u acc => max (w u) acc) 0 := by
  induction rows with
  | nil => simp at member
  | cons u rows ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp member with same | rest
    · rw [same]
      exact le_max_left _ _
    · exact (ih rest).trans (le_max_right _ _)

private theorem labelValue_eq_if_hit {B : Finset Triple} {w : ↥B → ℝ}
    (binary : ∀ t, w t = 1 ∨ w t = 2) (i : Fin 3) (j : ℕ) (present : incident B (i,j)) :
    labelValue i j w = if ∃ t ∈ coverHeavyRows w, t.val i = j then 2 else 1 := by
  let rows := (Finset.univ.filter (fun t : ↥B => t.val i = j)).toList
  have inRows (t : ↥B) : t ∈ rows ↔ t.val i = j := by simp [rows]
  change rows.foldr (fun t acc => max (w t) acc) 0 = _
  by_cases hit : ∃ t ∈ coverHeavyRows w, t.val i = j
  · rw [ite_eq_left hit]
    refine le_antisymm (foldMax_le w rows (by norm_num) ?_) ?_
    · intro t _
      rcases binary t with one | two
      · norm_num [one]
      · rw [two]
    · obtain ⟨t,heavy,label⟩ := hit
      simpa only [(mem_coverHeavyRows t).mp heavy] using
        weight_le_foldMax w rows t ((inRows t).mpr label)
  · rw [ite_eq_right hit]
    have onlyOne (t : ↥B) (member : t ∈ rows) : w t = 1 :=
      (binary t).resolve_right (fun two => hit ⟨t,(mem_coverHeavyRows t).mpr two,(inRows t).mp member⟩)
    refine le_antisymm (foldMax_le w rows (by norm_num) (fun t ht => (onlyOne t ht).le)) ?_
    obtain ⟨t,member,label⟩ := present
    let row : ↥B := ⟨t,member⟩
    have listed := (inRows row).mpr label
    simpa only [onlyOne row listed] using weight_le_foldMax w rows row listed

/-- On the prescribed rank, the peak circuit returns the top score exactly
when some perfect cover attains it. -/
theorem peakValue_eq_of_rank_hits {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (legal : RankInput B q w) :
    peakValue B q w =
      if ∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ)
      then 2*(q:ℝ) else 0 := by
  let labels (i : Fin 3) := B.image (fun t => t i)
  let hit (i : Fin 3) (j : ℕ) : Prop := ∃ t ∈ coverHeavyRows w, t.val i = j
  let missed (i : Fin 3) := (labels i).filter (fun j => ¬ hit i j)
  have shore (i : Fin 3) : (∑ j ∈ labels i, labelValue i j w) = 2*(q:ℝ)-(missed i).card := by
    calc
      _ = ∑ j ∈ labels i, (2 - if ¬ hit i j then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j member
        have present : incident B (i,j) := Finset.mem_image.mp member
        rw [labelValue_eq_if_hit legal.1 i j present]
        change (if hit i j then (2:ℝ) else 1) = _
        by_cases good : hit i j <;> norm_num [good]
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_filter]
        have card : (labels i).card = q := banks i
        simp only [Finset.sum_const,nsmul_eq_mul,card,missed]
        ring
  have total : labelSum B w = 6*(q:ℝ)-∑ i : Fin 3, ((missed i).card:ℝ) := by
    unfold labelSum
    calc
      _ = ∑ i : Fin 3, (2*(q:ℝ)-((missed i).card:ℝ)) := Finset.sum_congr rfl fun i _ => shore i
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const,nsmul_eq_mul]
        ring
  have peakIff := rank_peak_hits_iff banks legal
  by_cases peak : ∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) = 2*(q:ℝ)
  · have allHits := peakIff.mpr peak
    have none (i : Fin 3) : missed i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j member
      obtain ⟨inLabels,absent⟩ := Finset.mem_filter.mp member
      exact absent (allHits i j (Finset.mem_image.mp inLabels))
    have sumZero : (∑ i : Fin 3, ((missed i).card:ℝ)) = 0 := by simp [none]
    have clip : labelSum B w-(6*(q:ℝ)-1) = 1 := by rw [total,sumZero]; ring
    rw [ite_eq_left peak,peakValue,clip,max_eq_right (by norm_num : (0:ℝ) ≤ 1),mul_one]
  · have missing : ∃ (i : Fin 3) (j : ℕ), j ∈ missed i := by
      by_contra none
      apply peak
      apply peakIff.mp
      intro i j present
      by_contra absent
      exact none ⟨i,j,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr present,absent⟩⟩
    obtain ⟨i,j,member⟩ := missing
    have one : (1:ℝ) ≤ ((missed i).card:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j,member⟩)
    have large : (1:ℝ) ≤ ∑ k : Fin 3, ((missed k).card:ℝ) := one.trans
      (Finset.single_le_sum (fun k _ => Nat.cast_nonneg ((missed k).card)) (Finset.mem_univ i))
    have clip : labelSum B w-(6*(q:ℝ)-1) ≤ 0 := by rw [total]; linarith only [large]
    rw [ite_eq_right peak,peakValue,max_eq_left clip,mul_zero]

private theorem labelValue_const {B : Finset Triple} {c : ℝ} (nonneg : 0 ≤ c)
    (i : Fin 3) (j : ℕ) (present : incident B (i,j)) :
    labelValue (B := B) i j (fun _ => c) = c := by
  obtain ⟨t,mem,hit⟩ := present
  let rows := (Finset.univ.filter (fun t : ↥B => t.val i = j)).toList
  have listed : (⟨t,mem⟩ : ↥B) ∈ rows := by simpa [rows] using hit
  change rows.foldr (fun _ acc => max c acc) 0 = c
  exact le_antisymm (foldMax_le (fun _ => c) rows nonneg fun _ _ => le_rfl)
    (weight_le_foldMax (fun _ => c) rows ⟨t,mem⟩ listed)

/-- The peak circuit also respects every nonnegative uniform upper cap up to
and including the largest weight in the rank layer. -/
theorem peakValue_le_uniform {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (qPos : 0 < q)
    {c : ℝ} (nonneg : 0 ≤ c) (cutoff : c ≤ 2) :
    peakValue B q (fun _ => c) ≤ (q:ℝ)*c := by
  have shore (i : Fin 3) :
      (∑ j ∈ B.image (fun t => t i), labelValue (B := B) i j (fun _ => c)) = (q:ℝ)*c := by
    calc
      _ = ∑ _j ∈ B.image (fun t => t i), c := Finset.sum_congr rfl fun j mem =>
        labelValue_const nonneg i j (Finset.mem_image.mp mem)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,banks]
  have total : labelSum B (fun _ => c) = 3*(q:ℝ)*c := by
    unfold labelSum
    simp only [shore,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have one : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have difference := mul_nonneg (show 0 ≤ 6*(q:ℝ)-1 by linarith only [one]) (sub_nonneg.mpr cutoff)
  have clip : max 0 (3*(q:ℝ)*c-(6*(q:ℝ)-1)) ≤ c/2 :=
    max_le (by linarith only [nonneg]) (by nlinarith only [difference])
  rw [peakValue,total]
  have scaled := mul_le_mul_of_nonneg_left clip (by positivity : 0 ≤ 2*(q:ℝ))
  nlinarith only [scaled]

end PEqualNP.ResolutionCover.CoverPeaks
