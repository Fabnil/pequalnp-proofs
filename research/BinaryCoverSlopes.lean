import SubboardCovers
import PerfectCoverTernaryRelaxations

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF incident matchingFiber mem_matchingFiber perfect_iff_unique)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

/-- Binary weight vectors with exactly `q` entries of weight two. -/
def RankInput (B : Finset Triple) (q : ℕ) (w : ↥B → ℝ) : Prop :=
  (∀ t, w t = 1 ∨ w t = 2) ∧ (∑ t, w t) = ((B.card + q : ℕ) : ℝ)

def ExactRankOptimizer (B : Finset Triple) (q : ℕ) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ w, RankInput B q w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ F w) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w = weightedScore w (point b)

noncomputable def rankProbe {B : Finset Triple} (S : Finset ↥B) (t : ↥B) : ℝ :=
  if t ∈ S then 2 else 1

theorem weightedScore_rankProbe {B : Finset Triple} (S : Finset ↥B) (x : ↥B → ℝ) :
    weightedScore (rankProbe S) x = (∑ t, x t) + ∑ t ∈ S, x t := by
  classical
  unfold weightedScore
  calc
    _ = ∑ t, (x t + if t ∈ S then x t else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases mark : t ∈ S <;> simp [rankProbe, mark, two_mul]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_univ_mem]

theorem rankInput_rankProbe {B : Finset Triple} {q : ℕ} (S : Finset ↥B) (card : S.card = q) :
    RankInput B q (rankProbe S) := by
  refine ⟨fun t => ?_, ?_⟩
  · by_cases marked : t ∈ S <;> simp [rankProbe, marked]
  · simpa only [weightedScore, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_one, card, Nat.cast_add] using weightedScore_rankProbe S (fun _ => (1 : ℝ))

private theorem selected_card {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) : (selectedCoordinates b).card = q :=
  (card_selected_eq_of_perfect B b sat).trans (banks 0)

private theorem score_eq_selected_sum {B : Finset Triple} (w : ↥B → ℝ) (b : ↥B → Bool) :
    weightedScore w (point b) = ∑ t ∈ selectedCoordinates b, w t := by
  simp only [weightedScore, point, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, selectedCoordinates]

private theorem score_le_two_rank {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) {w : ↥B → ℝ}
    (cap : ∀ t, w t ≤ 2) (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B)) :
    weightedScore w (point b) ≤ 2 * (q : ℝ) := by
  rw [score_eq_selected_sum]
  calc
    _ ≤ ∑ _ ∈ selectedCoordinates b, (2 : ℝ) := Finset.sum_le_sum fun t _ => cap t
    _ = _ := by simp [selected_card banks b sat, nsmul_eq_mul, mul_comm]

private theorem rank_probe_score_lt {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (S : Finset ↥B)
    (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B)) (outside : ∃ t, b t = true ∧ t ∉ S) :
    weightedScore (rankProbe S) (point b) < 2 * (q : ℝ) := by
  rw [score_eq_selected_sum]
  obtain ⟨t, chosen, missing⟩ := outside
  calc
    _ < ∑ _ ∈ selectedCoordinates b, (2 : ℝ) := by
      refine Finset.sum_lt_sum (fun u _ => ?_) ⟨t, ?_, by norm_num [rankProbe, missing]⟩
      · by_cases marked : u ∈ S <;> norm_num [rankProbe, marked]
      · simpa [selectedCoordinates] using chosen
    _ = _ := by simp [selected_card banks b sat, nsmul_eq_mul, mul_comm]

theorem rank_optimizer_le_top {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactRankOptimizer B q F)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) {w : ↥B → ℝ}
    (legal : RankInput B q w) : F w ≤ 2 * (q : ℝ) := by
  obtain ⟨b, sat, hits⟩ := (exactness w legal).2
  rw [hits]
  refine score_le_two_rank banks (fun t => ?_) b sat
  rcases legal.1 t with value | value <;> norm_num [value]

theorem rank_cover_probe {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactRankOptimizer B q F)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) : RankInput B q (rankProbe (selectedCoordinates b)) ∧
      F (rankProbe (selectedCoordinates b)) = 2 * (q : ℝ) := by
  have size := selected_card banks b sat
  have legal := rankInput_rankProbe (selectedCoordinates b) size
  refine ⟨legal, le_antisymm (rank_optimizer_le_top exactness banks legal) ?_⟩
  have upper := (exactness _ legal).1 b sat
  rw [score_eq_selected_sum] at upper
  calc
    _ = ∑ _ ∈ selectedCoordinates b, (2 : ℝ) := by simp [size, nsmul_eq_mul, mul_comm]
    _ = ∑ t ∈ selectedCoordinates b, rankProbe (selectedCoordinates b) t :=
      Finset.sum_congr rfl (fun t ht => by simp [rankProbe, ht])
    _ ≤ _ := upper

private def slopeSupport {V : Type} [Fintype V] (p : V → ℕ) : Finset V :=
  Finset.univ.filter (fun t => 0 < p t)

@[simp] private theorem mem_slopeSupport {V : Type} [Fintype V] {p : V → ℕ} {t : V} :
    t ∈ slopeSupport p ↔ 0 < p t := by simp [slopeSupport]

private theorem sum_eq_mass_of_support {V : Type} [Fintype V] (p : V → ℕ) {S : Finset V}
    (support : slopeSupport p ⊆ S) : (∑ t ∈ S, p t) = ∑ t, p t := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ outside
  exact Nat.eq_zero_of_not_pos (fun pos => outside (support (mem_slopeSupport.mpr pos)))

private theorem support_card_le_mass {V : Type} [Fintype V] (p : V → ℕ) :
    (slopeSupport p).card ≤ ∑ t, p t := by
  calc
    _ = ∑ _ ∈ slopeSupport p, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ slopeSupport p, p t :=
      Finset.sum_le_sum (fun _ ht => mem_slopeSupport.mp ht)
    _ = _ := sum_eq_mass_of_support p (fun _ h => h)

private theorem exists_rank_with_tokens {V : Type} [Fintype V] (p : V → ℕ) (q : ℕ)
    (room : q ≤ Fintype.card V) (mass : q ≤ ∑ t, p t) :
    ∃ S : Finset V, S.card = q ∧ q ≤ ∑ t ∈ S, p t := by
  classical
  by_cases enough : q ≤ (slopeSupport p).card
  · obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq enough
    refine ⟨S, card, ?_⟩
    calc
      _ = ∑ _ ∈ S, (1 : ℕ) := by simp [card]
      _ ≤ _ := Finset.sum_le_sum (fun _ ht => mem_slopeSupport.mp (sub ht))
  · obtain ⟨S, sub, _, card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (slopeSupport p))
      (by omega : (slopeSupport p).card ≤ q) (by simpa using room)
    exact ⟨S, card, by rw [sum_eq_mass_of_support p sub]; exact mass⟩

/-- Any nonnegative integral slope dominated by the optimum on the prescribed
rank layer has total coefficient mass at most the size of a perfect cover. -/
theorem rank_slope_mass_le {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactRankOptimizer B q F)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (room : q ≤ B.card)
    (p : ↥B → ℕ)
    (below : ∀ w, RankInput B q w → weightedScore w (fun i => (p i : ℝ)) ≤ F w) :
    (∑ t, p t) ≤ q := by
  by_contra! large
  have count : q ≤ Fintype.card ↥B := by simpa using room
  obtain ⟨S, card, tokens⟩ := exists_rank_with_tokens p q count large.le
  have legal := rankInput_rankProbe S card
  have upper := (below _ legal).trans (rank_optimizer_le_top exactness banks legal)
  rw [weightedScore_rankProbe] at upper
  have natUpper : (∑ t, p t) + (∑ t ∈ S, p t) ≤ 2 * q := by exact_mod_cast upper
  omega

private theorem board_fiber_card (B : Finset Triple) (i : Fin 3) (j : ℕ) :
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

/-- At maximal mass the slope is a perfect-cover incidence vector. A rank probe
avoiding a missed label would give the slope a score above every cover. -/
theorem rank_slope_of_mass_eq {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactRankOptimizer B q F)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q + 3 ≤ B.card)
    (p : ↥B → ℕ)
    (below : ∀ w, RankInput B q w → weightedScore w (fun i => (p i : ℝ)) ≤ F w)
    (mass : (∑ t, p t) = q) :
    ∃ b, Satisfies b (perfectCNF B) ∧ (fun i => (p i : ℝ)) = point b := by
  classical
  have supportSmall : (slopeSupport p).card ≤ q := (support_card_le_mass p).trans_eq mass
  have hits : ∀ i j, incident B (i,j) → ∃ t ∈ slopeSupport p, t.val i = j := by
    intro i j present
    by_contra missing
    let outside : Finset ↥B := Finset.univ \ matchingFiber B (i,j)
    have supportOutside : slopeSupport p ⊆ outside := by
      intro t ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun conflict => missing ⟨t, ht, mem_matchingFiber.mp conflict⟩⟩
    have outsideLarge : q ≤ outside.card := by
      have fibers := (board_fiber_card B i j).trans_le (degree i j)
      dsimp only [outside]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
      omega
    obtain ⟨S, supportIn, staysOut, card⟩ := Finset.exists_subsuperset_card_eq supportOutside
      supportSmall outsideLarge
    have legal := rankInput_rankProbe S card
    obtain ⟨b, sat, optimum⟩ := (exactness _ legal).2
    obtain ⟨row, rowFit, _⟩ := (perfect_iff_unique B b).mp sat i j present
    have omitted : row ∉ S := fun member =>
      (Finset.mem_sdiff.mp (staysOut member)).2 (mem_matchingFiber.mpr rowFit.1)
    have lower := below _ legal
    have plateau : weightedScore (rankProbe S) (fun t => (p t : ℝ)) = 2 * (q : ℝ) := by
      rw [weightedScore_rankProbe]
      have tokens := sum_eq_mass_of_support p supportIn
      have total : (∑ t, p t) + (∑ t ∈ S, p t) = 2 * q := by omega
      exact_mod_cast total
    rw [plateau, optimum] at lower
    exact (not_lt_of_ge lower) (rank_probe_score_lt banks S b sat ⟨row, rowFit.2, omitted⟩)
  have coordinates (i : Fin 3) :
      (slopeSupport p).image (fun t => t.val i) = B.image (fun t => t i) := by
    ext j
    constructor
    · intro member
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩
    · intro member
      obtain ⟨t, ht, label⟩ := Finset.mem_image.mp member
      obtain ⟨u, hu, right⟩ := hits i j ⟨t, ht, label⟩
      exact Finset.mem_image.mpr ⟨u, hu, right⟩
  have imageCard (i : Fin 3) : ((slopeSupport p).image (fun t => t.val i)).card = q :=
    (congrArg Finset.card (coordinates i)).trans (banks i)
  have supportLarge : q ≤ (slopeSupport p).card := by
    rw [← imageCard 0]
    exact Finset.card_image_le
  have supportCard := le_antisymm supportSmall supportLarge
  have simple (t : ↥B) (ht : t ∈ slopeSupport p) : p t = 1 := by
    by_contra different
    have pos := mem_slopeSupport.mp ht
    have lt := Finset.sum_lt_sum (s := slopeSupport p) (f := fun _ => 1) (g := p)
      (fun _ member => mem_slopeSupport.mp member) ⟨t, ht, by omega⟩
    have oneSum : (∑ _ ∈ slopeSupport p, (1 : ℕ)) = q := by simp [supportCard]
    have tokenSum : (∑ u ∈ slopeSupport p, p u) = q :=
      (sum_eq_mass_of_support p (S := slopeSupport p) (fun _ h => h)).trans mass
    rw [oneSum, tokenSum] at lt
    exact (lt_irrefl _ lt)
  let b (t : ↥B) : Bool := decide (t ∈ slopeSupport p)
  refine ⟨b, (perfect_iff_unique B b).mpr ?_, ?_⟩
  · intro i j present
    have once : Set.InjOn (fun t : ↥B => t.val i) (slopeSupport p : Set ↥B) := by
      apply Finset.card_image_iff.mp
      rw [imageCard, supportCard]
    obtain ⟨t, ht, label⟩ := hits i j present
    refine ⟨t, ⟨label, decide_eq_true ht⟩, ?_⟩
    intro u hu
    exact once (of_decide_eq_true hu.2) ht (hu.1.trans label.symm)
  · funext t
    by_cases hit : t ∈ slopeSupport p
    · simp [point, b, simple t hit]
    · have zero : p t = 0 := Nat.eq_zero_of_not_pos (fun pos => hit (mem_slopeSupport.mpr pos))
      simp [point, b, zero]

/-- The slope of a dominated form attaining the optimum at a cover's own rank
probe equals that cover's indicator vector. -/
theorem rank_slope_eq_cover_of_attains {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactRankOptimizer B q F)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q + 3 ≤ B.card)
    (p : ↥B → ℕ)
    (below : ∀ w, RankInput B q w → weightedScore w (fun i => (p i : ℝ)) ≤ F w)
    (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B))
    (attains : weightedScore (rankProbe (selectedCoordinates b)) (fun i => (p i : ℝ)) =
      F (rankProbe (selectedCoordinates b))) : (fun i => (p i : ℝ)) = point b := by
  classical
  let S := selectedCoordinates b
  have coverScore := attains.trans (rank_cover_probe exactness banks b sat).2
  change weightedScore (rankProbe S) (fun t => (p t : ℝ)) = 2 * (q : ℝ) at coverScore
  have massLe := rank_slope_mass_le exactness banks (by omega) p below
  have partialLe : (∑ t ∈ S, p t) ≤ ∑ t, p t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have total : (∑ t, p t) + (∑ t ∈ S, p t) = 2 * q := by
    have hs := coverScore
    rw [weightedScore_rankProbe] at hs
    exact_mod_cast hs
  obtain ⟨c, fit, indicator⟩ := rank_slope_of_mass_eq exactness banks degree room p below (by omega)
  have sub : selectedCoordinates c ⊆ selectedCoordinates b := by
    intro t chosen
    by_contra missing
    have chosenTrue : c t = true := by simpa [selectedCoordinates] using chosen
    have lt := rank_probe_score_lt banks S c fit ⟨t, chosenTrue, missing⟩
    rw [← indicator, coverScore] at lt
    exact (lt_irrefl _ lt)
  have same := Finset.eq_of_subset_of_card_le sub
    (le_of_eq ((selected_card banks b sat).trans (selected_card banks c fit).symm))
  have bits : c = b := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simpa [selectedCoordinates] using Iff.of_eq (congrArg (fun C : Finset ↥B => t ∈ C) same)
  exact indicator.trans (congrArg point bits)

theorem rank_cover_score_le_top {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) {w : ↥B → ℝ}
    (legal : RankInput B q w) (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B)) :
    weightedScore w (point b) ≤ 2 * (q : ℝ) := by
  refine score_le_two_rank banks (fun t => ?_) b sat
  rcases legal.1 t with value | value <;> norm_num [value]

theorem rank_cover_probe_value {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) : RankInput B q (rankProbe (selectedCoordinates b)) ∧
      weightedScore (rankProbe (selectedCoordinates b)) (point b) = 2 * (q : ℝ) := by
  have size := selected_card banks b sat
  refine ⟨rankInput_rankProbe (selectedCoordinates b) size, ?_⟩
  rw [score_eq_selected_sum]
  calc
    _ = ∑ _ ∈ selectedCoordinates b, (2 : ℝ) :=
      Finset.sum_congr rfl (fun t ht => by simp [rankProbe, ht])
    _ = _ := by simp [size, nsmul_eq_mul, mul_comm]

private theorem rank_affine_fit_cap {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ} {ε : ℝ}
    (fit : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)+ε)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) :
    ∀ w, RankInput B q w → F w ≤ 2*(q:ℝ)+ε := by
  intro w legal
  obtain ⟨b, sat, bound⟩ := fit w legal
  exact bound.trans (add_le_add (rank_cover_score_le_top banks legal b sat) (le_refl _))

private theorem integer_slope_score {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}
    (legal : RankInput B q w) (p : ↥B → ℕ) :
    ∃ a : ℕ, weightedScore w (fun t => (p t:ℝ)) = (a:ℝ) := by
  classical
  let bit (t : ↥B) : ℕ := if w t = 2 then 2 else 1
  have cast (t : ↥B) : (bit t:ℝ) = w t := by
    rcases legal.1 t with one | two
    · norm_num [bit, one]
    · norm_num [bit, two]
  exact ⟨∑ t, bit t * p t, by simp [weightedScore, Nat.cast_sum, Nat.cast_mul, cast]⟩

private theorem integer_cover_score {B : Finset Triple} {q : ℕ} {w : ↥B → ℝ}
    (legal : RankInput B q w) (b : ↥B → Bool) :
    ∃ a : ℕ, weightedScore w (point b) = (a:ℝ) := by
  let p (t : ↥B) : ℕ := if b t then 1 else 0
  have cast : (fun t => (p t:ℝ)) = point b := by
    funext t
    cases h : b t <;> simp [p, point, h]
  rw [← cast]
  exact integer_slope_score legal p

private theorem integer_step {x y : ℝ} (integerX : ∃ a : ℕ, x = (a:ℝ))
    (integerY : ∃ b : ℕ, y = (b:ℝ)) (strict : x < y) : x + 1 ≤ y := by
  obtain ⟨a, rfl⟩ := integerX
  obtain ⟨b, rfl⟩ := integerY
  have order : a < b := by exact_mod_cast strict
  have step : a+1 ≤ b := Nat.succ_le_of_lt order
  exact_mod_cast step

private theorem integer_twice (q : ℕ) : ∃ a : ℕ, 2*(q:ℝ) = (a:ℝ) :=
  ⟨2*q, by simp⟩

/-- Rounding the comparison between integral rank scores removes the permitted
affine offset and the approximation error from slope domination. -/
private theorem affine_slope_exactly_dominated {B : Finset Triple} {q : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε γ β : ℝ}
    (fit : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)+ε)
    (p : ↥B → ℕ) (bias : -γ ≤ β) (margin : ε+γ < 1)
    (below : ∀ w, RankInput B q w → β + weightedScore w (fun t => (p t:ℝ)) ≤ F w) :
    ∃ G : (↥B → ℝ) → ℝ, ExactRankOptimizer B q G ∧
      ∀ w, RankInput B q w → weightedScore w (fun t => (p t:ℝ)) ≤ G w := by
  classical
  let covers : Finset (↥B → Bool) := Finset.univ.filter (fun b => Satisfies b (perfectCNF B))
  have memCovers (b : ↥B → Bool) : b ∈ covers ↔ Satisfies b (perfectCNF B) := by simp [covers]
  have existsBest (w : ↥B → ℝ) (legal : RankInput B q w) :
      ∃ b, Satisfies b (perfectCNF B) ∧ ∀ c, Satisfies c (perfectCNF B) →
        weightedScore w (point c) ≤ weightedScore w (point b) := by
    obtain ⟨c, sat, _⟩ := fit w legal
    obtain ⟨b, chosen, maximum⟩ := Finset.exists_max_image covers (fun b => weightedScore w (point b))
      ⟨c, (memCovers c).mpr sat⟩
    exact ⟨b, (memCovers b).mp chosen, fun z hz => maximum z ((memCovers z).mpr hz)⟩
  let G (w : ↥B → ℝ) : ℝ := if legal : RankInput B q w then
    weightedScore w (point (Classical.choose (existsBest w legal))) else 0
  have score (w : ↥B → ℝ) (legal : RankInput B q w) :
      G w = weightedScore w (point (Classical.choose (existsBest w legal))) := by
    simp [G, legal]
  have exactness : ExactRankOptimizer B q G := by
    intro w legal
    have best := Classical.choose_spec (existsBest w legal)
    rw [score w legal]
    exact ⟨best.2, _, best.1, rfl⟩
  refine ⟨G, exactness, ?_⟩
  intro w legal
  obtain ⟨b, sat, close⟩ := fit w legal
  apply le_trans _ ((exactness w legal).1 b sat)
  by_contra! larger
  have step := integer_step (integer_cover_score legal b) (integer_slope_score legal p) larger
  linarith only [step, close, below w legal, bias, margin]

/-- An affine term of controlled intercept cannot have more total slope mass
than the cover rank. -/
theorem rank_affine_mass_le {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ} {ε γ β : ℝ}
    (cap : ∀ w, RankInput B q w → F w ≤ 2*(q:ℝ)+ε) (room : q ≤ B.card) (p : ↥B → ℕ)
    (bias : -γ ≤ β) (margin : ε+γ < 1)
    (below : ∀ w, RankInput B q w → β + weightedScore w (fun t => (p t:ℝ)) ≤ F w) :
    (∑ t, p t) ≤ q := by
  by_contra! large
  have count : q ≤ Fintype.card ↥B := by simpa using room
  obtain ⟨S, card, tokens⟩ := exists_rank_with_tokens p q count large.le
  have legal := rankInput_rankProbe S card
  have lower : 2*(q:ℝ)+1 ≤ weightedScore (rankProbe S) (fun t => (p t:ℝ)) := by
    rw [weightedScore_rankProbe]
    have enough : 2*q+1 ≤ (∑ t, p t) + ∑ t ∈ S, p t := by omega
    exact_mod_cast enough
  linarith only [lower, cap _ legal, below _ legal, bias, margin]

private theorem rank_affine_bias_le_of_mass_eq {B : Finset Triple} {q : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε β : ℝ}
    (cap : ∀ w, RankInput B q w → F w ≤ 2*(q:ℝ)+ε) (room : q ≤ B.card) (p : ↥B → ℕ)
    (below : ∀ w, RankInput B q w → β + weightedScore w (fun t => (p t:ℝ)) ≤ F w)
    (mass : (∑ t, p t) = q) : β ≤ ε := by
  have count : q ≤ Fintype.card ↥B := by simpa using room
  obtain ⟨S, card, tokens⟩ := exists_rank_with_tokens p q count mass.ge
  have legal := rankInput_rankProbe S card
  have lower : 2*(q:ℝ) ≤ weightedScore (rankProbe S) (fun t => (p t:ℝ)) := by
    rw [weightedScore_rankProbe]
    have enough : 2*q ≤ (∑ t, p t) + ∑ t ∈ S, p t := by omega
    exact_mod_cast enough
  linarith only [lower, cap _ legal, below _ legal]

theorem rank_affine_cover_of_mass_eq {B : Finset Triple} {q : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε γ β : ℝ}
    (fit : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)+ε)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card) (p : ↥B → ℕ)
    (bias : -γ ≤ β) (margin : ε+γ < 1)
    (below : ∀ w, RankInput B q w → β + weightedScore w (fun t => (p t:ℝ)) ≤ F w)
    (mass : (∑ t, p t) = q) :
    β ≤ ε ∧ ∃ b, Satisfies b (perfectCNF B) ∧ (fun t => (p t:ℝ)) = point b := by
  obtain ⟨G, optimum, dominates⟩ := affine_slope_exactly_dominated fit p bias margin below
  exact ⟨rank_affine_bias_le_of_mass_eq (rank_affine_fit_cap fit banks) (by omega) p below mass,
    rank_slope_of_mass_eq optimum banks degree room p dominates mass⟩

private theorem rankProbe_slope_le_twice_mass {B : Finset Triple} (S : Finset ↥B) (p : ↥B → ℕ) :
    weightedScore (rankProbe S) (fun t => (p t:ℝ)) ≤ 2*((∑ t, p t : ℕ):ℝ) := by
  rw [weightedScore_rankProbe]
  have partialLe : (∑ t ∈ S, p t) ≤ ∑ t, p t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have total : (∑ t, p t) + (∑ t ∈ S, p t) ≤ 2*(∑ t, p t) := by omega
  exact_mod_cast total

private theorem rankProbe_slope_eq_twice_mass {B : Finset Triple} (S : Finset ↥B) (p : ↥B → ℕ)
    (inside : slopeSupport p ⊆ S) :
    weightedScore (rankProbe S) (fun t => (p t:ℝ)) = 2*((∑ t, p t : ℕ):ℝ) := by
  rw [weightedScore_rankProbe]
  have partialEq := sum_eq_mass_of_support p inside
  have total : (∑ t, p t) + (∑ t ∈ S, p t) = 2*(∑ t, p t) := by omega
  exact_mod_cast total

/-- A term attaining the approximate optimum at a cover probe has that cover's
indicator as its slope. -/
theorem rank_affine_eq_cover_of_attains {B : Finset Triple} {q : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε γ β : ℝ}
    (fit : ∀ w, RankInput B q w → ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)+ε)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card) (p : ↥B → ℕ)
    (bias : -γ ≤ β) (margin : ε+γ < 1)
    (below : ∀ w, RankInput B q w → β + weightedScore w (fun t => (p t:ℝ)) ≤ F w)
    (b : ↥B → Bool) (sat : Satisfies b (perfectCNF B)) (accurate : 2*ε < 1)
    (peak : 2*(q:ℝ)-ε ≤ F (rankProbe (selectedCoordinates b)))
    (hits : β + weightedScore (rankProbe (selectedCoordinates b)) (fun t => (p t:ℝ)) =
      F (rankProbe (selectedCoordinates b))) : (fun t => (p t:ℝ)) = point b := by
  classical
  have cap := rank_affine_fit_cap fit banks
  have massLe := rank_affine_mass_le cap (by omega) p bias margin below
  have supportSmall := (support_card_le_mass p).trans massLe
  have massEq : (∑ t, p t) = q := by
    apply le_antisymm massLe
    have every : (B.image (fun t => t 0)) ⊆ (slopeSupport p).image (fun t => t.val 0) := by
      intro j member
      by_contra missing
      obtain ⟨row, rowIn, atLabel⟩ := Finset.mem_image.mp member
      let outside : Finset ↥B := Finset.univ \ matchingFiber B (0,j)
      have supportOutside : slopeSupport p ⊆ outside := by
        intro t ht
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun conflict =>
          missing (Finset.mem_image.mpr ⟨t,ht,mem_matchingFiber.mp conflict⟩)⟩
      have outsideLarge : q ≤ outside.card := by
        have fibers := (board_fiber_card B 0 j).trans_le (degree 0 j)
        dsimp only [outside]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
        omega
      obtain ⟨S, supportIn, avoids, card⟩ := Finset.exists_subsuperset_card_eq supportOutside
        supportSmall outsideLarge
      have legal := rankInput_rankProbe S card
      obtain ⟨c, ok, near⟩ := fit (rankProbe S) legal
      obtain ⟨t, tFit, _⟩ := (perfect_iff_unique B c).mp ok 0 j ⟨row,rowIn,atLabel⟩
      have omitted : t ∉ S := fun member => (Finset.mem_sdiff.mp (avoids member)).2
        (mem_matchingFiber.mpr tFit.1)
      have loss := integer_step (integer_cover_score legal c) (integer_twice q)
        (rank_probe_score_lt banks S c ok ⟨t,tFit.2,omitted⟩)
      have full := rankProbe_slope_eq_twice_mass S p supportIn
      have atCover := rankProbe_slope_le_twice_mass (selectedCoordinates b) p
      linarith only [loss, near, full, atCover, below _ legal, hits, peak, accurate]
    have cardImage := Finset.card_le_card every
    rw [banks 0] at cardImage
    exact cardImage.trans (Finset.card_image_le.trans (support_card_le_mass p))
  have biasUpper := rank_affine_bias_le_of_mass_eq cap (by omega) p below massEq
  obtain ⟨G, optimum, dominates⟩ := affine_slope_exactly_dominated fit p bias margin below
  obtain ⟨legal, best⟩ := rank_cover_probe optimum banks b sat
  have highScore : 2*(q:ℝ) ≤ weightedScore (rankProbe (selectedCoordinates b)) (fun t => (p t:ℝ)) := by
    by_contra! strict
    have gap := integer_step (integer_slope_score legal p) (integer_twice q) strict
    linarith only [gap, peak, hits, biasUpper, accurate]
  have exactScore := le_antisymm (dominates _ legal) (best.trans_le highScore)
  exact rank_slope_eq_cover_of_attains optimum banks degree room p dominates b sat exactScore

end PEqualNP.ResolutionCover.BalancedSlice
