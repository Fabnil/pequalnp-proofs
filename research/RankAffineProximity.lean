import RankCircuitLowerBound
import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open BalancedSlice (RankInput rankProbe weightedScore_rankProbe rankInput_rankProbe
  rank_cover_probe_value)
open PerfectCover (Triple perfectCNF perfect_iff_unique matchingFiber mem_matchingFiber)
open Polytope (l1Distance point selectedCoordinates weightedScore)
open scoped BigOperators

private theorem fiber_card (B : Finset Triple) (i : Fin 3) (j : ℕ) :
    (matchingFiber B (i,j)).card = (degreeFiber B i j).card := by
  classical
  have rows : (matchingFiber B (i,j)).image Subtype.val = degreeFiber B i j := by
    ext t
    rw [Finset.mem_image, mem_degreeFiber]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, mem_matchingFiber.mp hu⟩
    · rintro ⟨ht, hit⟩
      exact ⟨⟨t, ht⟩, mem_matchingFiber.mpr hit, rfl⟩
  rw [← rows, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Excluding all rows at a specified set of labels leaves room for a rank
probe as long as their degree budget is at most half the board. -/
theorem rank_shore_avoidance_count {B : Finset Triple} {q : ℕ} (half : B.card=2*q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (i : Fin 3) (J : Finset ℕ)
    (room : 3*J.card≤q) : q ≤ (Finset.univ.filter (fun t : ↥B => t.val i ∉ J)).card := by
  classical
  let excluded := Finset.univ.filter (fun t : ↥B => t.val i ∈ J)
  have byLabel : excluded = J.biUnion (fun j => matchingFiber B (i,j)) := by
    ext t
    simp only [excluded, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_matchingFiber]
    constructor
    · intro inside
      exact ⟨t.val i, inside, rfl⟩
    · rintro ⟨j, inside, rfl⟩
      exact inside
  have small : excluded.card ≤ J.card*3 := by
    rw [byLabel]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => (fiber_card B i j).trans_le (degree i j))
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥B))
    (fun t => t.val i ∈ J)
  rw [Finset.card_univ, Fintype.card_coe, half] at total
  change excluded.card + _ = 2*q at total
  omega

private theorem cover_card {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) : (selectedCoordinates b).card=q :=
  (card_selected_eq_of_perfect B b sat).trans (banks 0)

private theorem point_mass {V : Type} [Fintype V] (b : V → Bool) :
    (∑ t, point b t) = ((selectedCoordinates b).card:ℝ) := by
  simp only [point, Finset.sum_boole, selectedCoordinates]

theorem rank_probe_score_add_omissions {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q) (S : Finset ↥B) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) :
    weightedScore (rankProbe S) (point b) + (((selectedCoordinates b) \ S).card:ℝ) = 2*(q:ℝ) := by
  classical
  let chosen := selectedCoordinates b
  have overlap : (∑ t ∈ S, point b t) = ((chosen ∩ S).card:ℝ) := by
    have byFilter : S.filter (fun t => b t = true) = chosen ∩ S := by
      ext t
      simp [chosen, selectedCoordinates, and_comm]
    simp only [point, Finset.sum_boole, byFilter]
  have split : ((chosen ∩ S).card:ℝ) + ((chosen \ S).card:ℝ) = (q:ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff chosen S).trans (cover_card banks b sat)
  rw [weightedScore_rankProbe, point_mass, overlap, cover_card banks b sat]
  change (q:ℝ) + ((chosen ∩ S).card:ℝ) + ((chosen \ S).card:ℝ) = _
  linarith only [split]

private theorem card_omissions_ge_of_avoids_labels {B : Finset Triple}
    (S : Finset ↥B) (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B))
    (i : Fin 3) (J : Finset ℕ) (present : J ⊆ B.image (fun t => t i))
    (avoids : ∀ t ∈ S, t.val i ∉ J) : J.card ≤ ((selectedCoordinates b) \ S).card := by
  classical
  let lost := (selectedCoordinates b) \ S
  have labels : J ⊆ lost.image (fun t => t.val i) := by
    intro j hj
    obtain ⟨row, inB, atLabel⟩ := Finset.mem_image.mp (present hj)
    obtain ⟨t, h, _⟩ := (perfect_iff_unique B b).mp sat i j ⟨row,inB,atLabel⟩
    have off : t ∉ S := fun inside => avoids t inside (h.1.symm ▸ hj)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_sdiff.mpr ⟨by simp [selectedCoordinates,h.2],off⟩, h.1⟩
  exact (Finset.card_le_card labels).trans Finset.card_image_le

theorem rank_probe_score_le_of_avoids_labels {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q) (S : Finset ↥B) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) (i : Fin 3) (J : Finset ℕ)
    (present : J ⊆ B.image (fun t => t i)) (avoids : ∀ t ∈ S, t.val i ∉ J) :
    weightedScore (rankProbe S) (point b) + (J.card:ℝ) ≤ 2*(q:ℝ) := by
  have count : (J.card:ℝ) ≤ (((selectedCoordinates b) \ S).card:ℝ) := by
    exact_mod_cast card_omissions_ge_of_avoids_labels S b sat i J present avoids
  linarith only [count, rank_probe_score_add_omissions banks S b sat]

private def positiveRows {V : Type} [Fintype V] (p : V → ℕ) : Finset V :=
  Finset.univ.filter (fun t => 0 < p t)

@[simp] private theorem mem_positiveRows {V : Type} [Fintype V] (p : V → ℕ) (t : V) :
    t ∈ positiveRows p ↔ 0 < p t := by simp [positiveRows]

private theorem mass_on_support {V : Type} [Fintype V] (p : V → ℕ) {S : Finset V}
    (fits : positiveRows p ⊆ S) : (∑ t ∈ S,p t) = ∑ t,p t := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ outside
  exact Nat.eq_zero_of_not_pos (fun positive => outside (fits ((mem_positiveRows _ _).mpr positive)))

private theorem support_card_le_total {V : Type} [Fintype V] (p : V → ℕ) :
    (positiveRows p).card ≤ ∑ t,p t := by
  calc
    _ = ∑ _ ∈ positiveRows p, (1:ℕ) := by simp
    _ ≤ ∑ t ∈ positiveRows p, p t := Finset.sum_le_sum (fun t ht => (mem_positiveRows _ t).mp ht)
    _ = _ := mass_on_support p (fun _ h => h)

private theorem pick_rank_subset {V : Type} [Fintype V] (p : V → ℕ) (q : ℕ)
    (available : Finset V) (large : q≤available.card) (kept : positiveRows p ⊆ available) :
    ∃ S ⊆ available, S.card=q ∧ min q (∑ t,p t) ≤ ∑ t ∈ S,p t ∧
      (S ⊆ positiveRows p ∨ positiveRows p ⊆ S) := by
  classical
  by_cases enough : q ≤ (positiveRows p).card
  · obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq enough
    refine ⟨S,sub.trans kept,card,?_,Or.inl sub⟩
    calc
      _ ≤ q := min_le_left ..
      _ = ∑ _ ∈ S, (1:ℕ) := by simp [card]
      _ ≤ _ := Finset.sum_le_sum fun t ht => (mem_positiveRows _ t).mp (sub ht)
  · obtain ⟨S, sub, within, card⟩ := Finset.exists_subsuperset_card_eq kept (by omega) large
    refine ⟨S,within,card,?_,Or.inr sub⟩
    rw [mass_on_support p sub]
    exact min_le_right ..

private theorem rank_tokens_lower (m q t : ℕ) (large : min q m ≤ t) : 2*q ≤ m+t+2*(q-m) := by
  by_cases fits : q ≤ m
  · rw [min_eq_left fits] at large
    omega
  · rw [min_eq_right (by omega : m≤q)] at large
    omega

private theorem integral_l1_eq {V : Type} [Fintype V] [DecidableEq V] (p : V → ℕ) (b : V → Bool) :
    l1Distance (fun t => (p t:ℝ)) (point b) = ((∑ t,p t : ℕ):ℝ) - ((selectedCoordinates b).card:ℝ) +
      2*(((selectedCoordinates b) \ positiveRows p).card:ℝ) := by
  let lost := (selectedCoordinates b) \ positiveRows p
  have value (t : V) : |(p t:ℝ) - point b t| = (p t:ℝ) - point b t +
      2*(if t ∈ lost then (1:ℝ) else 0) := by
    by_cases zero : p t = 0
    · cases hit : b t <;> norm_num [point, lost, selectedCoordinates, zero, hit]
    · have positive := Nat.pos_of_ne_zero zero
      have nonzero : (1:ℝ) ≤ (p t:ℝ) := by exact_mod_cast positive
      have weak : (0:ℝ) ≤ (p t:ℝ) := by positivity
      have outside : t ∉ lost := by simp [lost, positive]
      cases hit : b t
      · simp [point, hit, outside, abs_of_nonneg weak]
      · simp [point, hit, outside, abs_of_nonneg (sub_nonneg.mpr nonzero)]
  have indicators : (∑ t, if t ∈ lost then (1:ℝ) else 0) = (lost.card:ℝ) := by
    rw [Finset.sum_boole, Finset.filter_univ_mem]
  unfold l1Distance
  simp_rw [value]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, point_mass, indicators, Nat.cast_sum]

private theorem outside_support_card {V : Type} [DecidableEq V] {S P C : Finset V} {D q : ℕ}
    (size : S.card=q) (large : q ≤ P.card+D) (nested : S ⊆ P ∨ P ⊆ S)
    (outside : (C \ S).card ≤ D) : (C \ P).card ≤ 2*D := by
  rcases nested with marked | pads
  · have fewer := Finset.card_le_card (Finset.sdiff_subset_sdiff_right (u:=C) marked)
    omega
  · have padding := Finset.card_sdiff_add_card_eq_card pads
    have fits : C \ P ⊆ (C \ S) ∪ (S \ P) := by
      intro x hx
      obtain ⟨inC, offP⟩ := Finset.mem_sdiff.mp hx
      by_cases inS : x ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inS,offP⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inC,inS⟩)
    have bound := (Finset.card_le_card fits).trans (Finset.card_union_le _ _)
    omega

/-- An upper comparison on all legal probes and a lower estimate on each
perfect cover's own probe. -/
def RankCoverPeakCertificate (B : Finset Triple) (q : ℕ) (F : (↥B → ℝ) → ℝ)
    (ε : ℝ) : Prop :=
  (∀ w, RankInput B q w →
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε) ∧
  ∀ b, Satisfies b (perfectCNF B) →
    2 * (q : ℝ) - ε ≤ F (rankProbe (selectedCoordinates b))

theorem ApproximatesRankOptimizer.coverPeakCertificate
    {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ} {ε : ℝ}
    (approx : ApproximatesRankOptimizer B q F ε)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) :
    RankCoverPeakCertificate B q F ε := by
  refine ⟨fun w legal => (approx w legal).2, ?_⟩
  intro b valid
  obtain ⟨legal, score⟩ := rank_cover_probe_value banks b valid
  have lower := (approx _ legal).1 b valid
  linarith only [lower, score]

/-- A dominated integral affine term has bounded mass and is close in `l1`
to a perfect cover, with loss controlled by its intercept and mass deficit. -/
theorem rank_affine_proximity_of_upper {B : Finset Triple} {q E k : ℕ} {F : (↥B → ℝ) → ℝ} {ε β : ℝ}
    (half : B.card=2*q) (qLarge : 3≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (upper : ∀ w, RankInput B q w →
      ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε)
    (error : ε≤(E:ℝ)) (p : ↥B → ℕ)
    (bias : -(k:ℝ)≤β)
    (below : ∀ w, RankInput B q w → β+weightedScore w (fun t => (p t:ℝ))≤F w) :
    (∑ t,p t)≤q+k+E ∧ ∃ b, Satisfies b (perfectCNF B) ∧
      l1Distance (fun t => (p t:ℝ)) (point b) ≤ ((11*(k+E)+20*(q-(∑ t,p t)) : ℕ):ℝ) := by
  classical
  let m := ∑ t,p t
  let K := k+E
  let D := K+2*(q-m)
  have probe_bound (S : Finset ↥B) (size : S.card=q) :
      ∃ b, Satisfies b (perfectCNF B) ∧
        m+(∑ t ∈ S,p t)+((selectedCoordinates b) \ S).card ≤ 2*q+K := by
    have legal := rankInput_rankProbe S size
    obtain ⟨b,valid,near⟩ := upper _ legal
    have affine := below _ legal
    rw [weightedScore_rankProbe] at affine
    have bound : ((m:ℕ):ℝ)+((∑ t ∈ S,p t : ℕ):ℝ)+(((selectedCoordinates b) \ S).card:ℝ) ≤
        ((2*q+K : ℕ):ℝ) := by
      have totalCast : (m:ℝ) = ∑ t : ↥B, (p t:ℝ) := by
        dsimp only [m]
        rw [Nat.cast_sum]
      have capCast : ((2*q+K : ℕ):ℝ) = 2*(q:ℝ)+(k:ℝ)+(E:ℝ) := by simp [K, add_assoc]
      rw [totalCast, Nat.cast_sum, capCast]
      linarith only [affine, near, rank_probe_score_add_omissions banks S b valid, error, bias]
    exact ⟨b,valid,by exact_mod_cast bound⟩
  have room : q ≤ (Finset.univ : Finset ↥B).card := by
    rw [Finset.card_univ,Fintype.card_coe,half]
    omega
  obtain ⟨S,_,size,tokens,nested⟩ := pick_rank_subset p q Finset.univ room (Finset.subset_univ _)
  obtain ⟨b,valid,score⟩ := probe_bound S size
  have massLe : m≤q+K := by
    by_cases fits : q ≤ m
    · have enough := tokens
      change min q m ≤ ∑ t ∈ S,p t at enough
      rw [min_eq_left fits] at enough
      omega
    · omega
  have offProbe : ((selectedCoordinates b) \ S).card ≤ D := by
    have enough := rank_tokens_lower m q (∑ t ∈ S,p t) tokens
    dsimp only [D]
    omega
  have count : (selectedCoordinates b).card = q := cover_card banks b valid
  have bound : m+2*((selectedCoordinates b) \ positiveRows p).card ≤ q+(11*K+20*(q-m)) := by
    by_cases broad : 3*(D+1) ≤ q
    · let allLabels := B.image (fun t => t 0)
      let covered := (positiveRows p).image (fun t => t.val 0)
      let missed := allLabels \ covered
      have coveredSubset : covered ⊆ allLabels := by
        intro j hj
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image_of_mem _ t.property
      have missedSmall : missed.card ≤ D := by
        by_contra! extra
        obtain ⟨J, included, cardJ⟩ := Finset.exists_subset_card_eq (show D+1 ≤ missed.card by omega)
        let available := Finset.univ.filter (fun t : ↥B => t.val 0 ∉ J)
        have availableLarge : q ≤ available.card :=
          rank_shore_avoidance_count half degree 0 J (by simpa only [cardJ] using broad)
        have keeps : positiveRows p ⊆ available := by
          intro t ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun inJ => ?_⟩
          exact (Finset.mem_sdiff.mp (included inJ)).2 (Finset.mem_image_of_mem _ ht)
        obtain ⟨R, inside, cardR, enough, _⟩ := pick_rank_subset p q available availableLarge keeps
        obtain ⟨c,sat,boundR⟩ := probe_bound R cardR
        have omits : J.card ≤ ((selectedCoordinates c) \ R).card :=
          card_omissions_ge_of_avoids_labels R c sat 0 J
            (fun _ hj => (Finset.mem_sdiff.mp (included hj)).1)
            (fun t ht => (Finset.mem_filter.mp (inside ht)).2)
        have many := rank_tokens_lower m q (∑ t ∈ R,p t) enough
        dsimp only [D] at cardJ
        omega
      have sameRank : allLabels.card = q := banks 0
      have partition := Finset.card_sdiff_add_card_eq_card coveredSubset
      have few : covered.card ≤ (positiveRows p).card := Finset.card_image_le
      have supportLarge : q ≤ (positiveRows p).card+D := by
        change missed.card+covered.card=allLabels.card at partition
        omega
      have close := outside_support_card size supportLarge nested offProbe
      dsimp only [D] at close
      omega
    · have someLoss : 1≤D := by omega
      have trivial : ((selectedCoordinates b) \ positiveRows p).card ≤ q :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq count
      dsimp only [D] at broad someLoss
      omega
  refine ⟨by simpa only [K,Nat.add_assoc] using massLe, b, valid, ?_⟩
  rw [integral_l1_eq, count]
  have cast : (m:ℝ)+2*(((selectedCoordinates b) \ positiveRows p).card:ℝ) ≤
      (q:ℝ)+((11*K+20*(q-m) : ℕ):ℝ) := by exact_mod_cast bound
  change (m:ℝ) - (q:ℝ) + 2*(((selectedCoordinates b) \ positiveRows p).card:ℝ) ≤
    ((11*K+20*(q-m) : ℕ):ℝ)
  linarith only [cast]

/-- A dominated integral affine term has bounded mass and is close in `l1`
to a perfect cover, with loss controlled by its intercept and mass deficit. -/
theorem rank_affine_proximity {B : Finset Triple} {q E k : ℕ} {F : (↥B → ℝ) → ℝ} {ε β : ℝ}
    (half : B.card=2*q) (qLarge : 3≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (approx : ApproximatesRankOptimizer B q F ε) (error : ε≤(E:ℝ)) (p : ↥B → ℕ)
    (bias : -(k:ℝ)≤β)
    (below : ∀ w, RankInput B q w → β+weightedScore w (fun t => (p t:ℝ))≤F w) :
    (∑ t,p t)≤q+k+E ∧ ∃ b, Satisfies b (perfectCNF B) ∧
      l1Distance (fun t => (p t:ℝ)) (point b) ≤ ((11*(k+E)+20*(q-(∑ t,p t)) : ℕ):ℝ) :=
  rank_affine_proximity_of_upper half qLarge banks degree (fun w legal => (approx w legal).2)
    error p bias below

end PEqualNP.ResolutionCover.ScaledMaxPlus
