import RankAffineProximity

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF perfect_iff_unique)
open Polytope (point selectedCoordinates weightedScore l1Distance)
open ScaledMaxPlus (ApproximatesRankOptimizer rank_shore_avoidance_count
  rank_probe_score_le_of_avoids_labels)
open scoped BigOperators

private theorem own_probe_distance_le {B : Finset Triple} (b : ↥B → Bool) (p : ↥B → ℕ) :
    l1Distance (fun t => (p t:ℝ)) (point b) ≤
      weightedScore (rankProbe (selectedCoordinates b)) (fun t => (p t:ℝ)) -
      weightedScore (rankProbe (selectedCoordinates b)) (point b) +
      3 * (((selectedCoordinates b).filter (fun t => p t = 0)).card : ℝ) := by
  classical
  let C := selectedCoordinates b
  let zeros := C.filter (fun t => p t = 0)
  let w := rankProbe C
  have pointwise (t : ↥B) :
      |(p t:ℝ)-point b t| ≤ w t*((p t:ℝ)-point b t)+(if t ∈ zeros then 3 else 0) := by
    by_cases selected : b t = true
    · have mem : t ∈ C := by simp [C,selectedCoordinates,selected]
      by_cases zero : p t = 0
      · norm_num [w,rankProbe,point,selected,zeros,mem,zero]
      · have one : (1:ℝ) ≤ (p t:ℝ) := by
          exact_mod_cast (show 1 ≤ p t by omega)
        simp [w,rankProbe,point,selected,zeros,mem,zero,abs_of_nonneg (sub_nonneg.mpr one)]
        linarith only [one]
    · have out : t ∉ C := by simp [C,selectedCoordinates,selected]
      have nonnegative : 0 ≤ (p t:ℝ) := Nat.cast_nonneg _
      simp [w,rankProbe,point,selected,zeros,out,abs_of_nonneg nonnegative]
  have indicators : (∑ t : ↥B, if t ∈ zeros then (3:ℝ) else 0) = 3*(zeros.card:ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
    simp [nsmul_eq_mul,mul_comm]
  calc
    _ ≤ ∑ t : ↥B, (w t*((p t:ℝ)-point b t)+(if t ∈ zeros then 3 else 0)) :=
      Finset.sum_le_sum fun t _ => pointwise t
    _ = _ := by
      change _ = weightedScore w (fun t => (p t:ℝ))-weightedScore w (point b)+3*(zeros.card:ℝ)
      simp only [weightedScore,Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,indicators]

/-- A slope attaining the value on a cover's own rank probe contains almost all
of its chosen rows. The negative intercept bounds the remaining coefficient excess. -/
theorem rank_own_cover_proximity_of_peak {B : Finset Triple} {q E k : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε β : ℝ}
    (half : B.card = 2*q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (room : 3*(2*E+1) ≤ q) (error : ε ≤ (E:ℝ))
    (upperRank : ∀ w, RankInput B q w →
      ∃ c, Satisfies c (perfectCNF B) ∧ F w ≤ weightedScore w (point c) + ε)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B))
    (peak : 2 * (q : ℝ) - ε ≤ F (rankProbe (selectedCoordinates b)))
    (p : ↥B → ℕ) (bias : -(k:ℝ) ≤ β)
    (below : ∀ w, RankInput B q w → β+weightedScore w (fun t => (p t:ℝ)) ≤ F w)
    (attains : β+weightedScore (rankProbe (selectedCoordinates b)) (fun t => (p t:ℝ)) =
      F (rankProbe (selectedCoordinates b))) :
    q-2*E ≤ (∑ t, p t) ∧ l1Distance (fun t => (p t:ℝ)) (point b) ≤ ((k+7*E:ℕ):ℝ) := by
  classical
  let C := selectedCoordinates b
  let zeros := C.filter (fun t => p t = 0)
  let w := rankProbe C
  have Ccard : C.card = q := (card_selected_eq_of_perfect B b fit).trans (banks 0)
  have memC (t : ↥B) : t ∈ C ↔ b t = true := by simp [C,selectedCoordinates]
  have ownLegal : RankInput B q w := rankInput_rankProbe C Ccard
  have ownScore : weightedScore w (point b) = 2*(q:ℝ) := (rank_cover_probe_value banks b fit).2
  change β+weightedScore w (fun t => (p t:ℝ)) = F w at attains
  have ownLower : 2 * (q : ℝ) - ε ≤ F w := peak
  have counted : zeros.card ≤ 2*E := by
    by_contra! tooMany
    obtain ⟨R,smallR,Rcard⟩ := Finset.exists_subset_card_eq (show 2*E+1 ≤ zeros.card by omega)
    have Rsub : R ⊆ C := smallR.trans (Finset.filter_subset _ _)
    have isZero (t : ↥B) (ht : t ∈ R) : p t = 0 := (Finset.mem_filter.mp (smallR ht)).2
    have unique (u t : ↥B) (hu : u ∈ C) (ht : t ∈ C)
        (same : u.val 0 = t.val 0) : u = t := by
      have present : incident B (0,t.val 0) := ⟨t.val,t.property,rfl⟩
      obtain ⟨_,_,only⟩ := (perfect_iff_unique _ _).mp fit 0 (t.val 0) present
      exact (only u ⟨same,(memC u).mp hu⟩).trans (only t ⟨rfl,(memC t).mp ht⟩).symm
    let J := R.image (fun t : ↥B => t.val 0)
    have Jcard : J.card = R.card := by
      apply Finset.card_image_iff.mpr
      intro u hu t ht same
      exact unique u t (Rsub hu) (Rsub ht) same
    have present : J ⊆ B.image (fun t => t 0) := by
      intro j hj
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨t.val,t.property,rfl⟩
    let available := Finset.univ.filter (fun t : ↥B => t.val 0 ∉ J)
    have enough : q ≤ available.card := rank_shore_avoidance_count half degree 0 J (by rwa [Jcard,Rcard])
    have keptAllowed : C \ R ⊆ available := by
      intro t ht
      obtain ⟨chosen,kept⟩ := Finset.mem_sdiff.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro bad
      obtain ⟨u,hu,same⟩ := Finset.mem_image.mp bad
      exact kept (unique u t (Rsub hu) chosen same ▸ hu)
    have keptSmall : (C \ R).card ≤ q := (Finset.card_le_card Finset.sdiff_subset).trans_eq Ccard
    obtain ⟨S,included,allowed,Ssize⟩ := Finset.exists_subsuperset_card_eq keptAllowed keptSmall enough
    have legal := rankInput_rankProbe S Ssize
    obtain ⟨d,valid,upper⟩ := upperRank (rankProbe S) legal
    have avoids (t : ↥B) (ht : t ∈ S) : t.val 0 ∉ J := (Finset.mem_filter.mp (allowed ht)).2
    have trueUpper := rank_probe_score_le_of_avoids_labels banks S d valid 0 J present avoids
    have zeroSum : (∑ t ∈ R, (p t:ℝ)) = 0 := by
      exact Finset.sum_eq_zero fun t ht => by simp [isZero t ht]
    have keptSum : (∑ t ∈ C \ R, (p t:ℝ)) = ∑ t ∈ C, (p t:ℝ) := by
      simpa only [zeroSum,add_zero] using (Finset.sum_sdiff (f := fun t => (p t:ℝ)) Rsub)
    have compare : weightedScore w (fun t => (p t:ℝ)) ≤
        weightedScore (rankProbe S) (fun t => (p t:ℝ)) := by
      change weightedScore (rankProbe C) (fun t => (p t:ℝ)) ≤ _
      rw [weightedScore_rankProbe,weightedScore_rankProbe,← keptSum]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (p t:ℝ))
        included (fun t _ _ => Nat.cast_nonneg (p t)))
    have gap : (J.card:ℝ) = 2*(E:ℝ)+1 := by
      exact_mod_cast Jcard.trans Rcard
    have lower := below (rankProbe S) legal
    linarith only [ownLower,attains,compare,lower,upper,trueUpper,gap,error]
  have mass : q-2*E ≤ ∑ t, p t := by
    let nonzeros := C.filter (fun t => p t ≠ 0)
    have sizes : zeros.card + nonzeros.card = q :=
      (Finset.card_filter_add_card_filter_not (s := C) (fun t => p t = 0)).trans Ccard
    have enough : nonzeros.card ≤ ∑ t, p t := calc
      _ = ∑ _ ∈ nonzeros, 1 := by simp
      _ ≤ ∑ t ∈ nonzeros, p t := Finset.sum_le_sum fun t ht => by
        have diff : p t ≠ 0 := (Finset.mem_filter.mp ht).2
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  refine ⟨mass,?_⟩
  obtain ⟨d,valid,upper⟩ := upperRank w ownLegal
  have trueUpper := rank_cover_score_le_top banks ownLegal d valid
  have dist := own_probe_distance_le b p
  change l1Distance (fun t => (p t:ℝ)) (point b) ≤
    weightedScore w (fun t => (p t:ℝ))-weightedScore w (point b)+3*(zeros.card:ℝ) at dist
  have zeroCap : (zeros.card:ℝ) ≤ 2*(E:ℝ) := by exact_mod_cast counted
  push_cast
  linarith only [dist,ownScore,attains,bias,error,upper,trueUpper,zeroCap]

/-- A slope attaining the value on a cover's own rank probe contains almost all
of its chosen rows. The negative intercept bounds the remaining coefficient excess. -/
theorem rank_own_cover_proximity {B : Finset Triple} {q E k : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε β : ℝ}
    (half : B.card = 2*q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (room : 3*(2*E+1) ≤ q) (error : ε ≤ (E:ℝ))
    (approx : ApproximatesRankOptimizer B q F ε)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B))
    (p : ↥B → ℕ) (bias : -(k:ℝ) ≤ β)
    (below : ∀ w, RankInput B q w → β+weightedScore w (fun t => (p t:ℝ)) ≤ F w)
    (attains : β+weightedScore (rankProbe (selectedCoordinates b)) (fun t => (p t:ℝ)) =
      F (rankProbe (selectedCoordinates b))) :
    q-2*E ≤ (∑ t, p t) ∧ l1Distance (fun t => (p t:ℝ)) (point b) ≤ ((k+7*E:ℕ):ℝ) :=
  let cert := approx.coverPeakCertificate banks
  rank_own_cover_proximity_of_peak half banks degree room error cert.1 b fit (cert.2 b fit)
    p bias below attains

end PEqualNP.ResolutionCover.BalancedSlice
