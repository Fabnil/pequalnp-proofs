import PositiveRestrictionWires

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore selectedCoordinates)
open BinaryWeights (markedZeroProjection projected_zero_marked_score minimumProbe)
open MonotoneReal (bitValue)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

private def lostPartPairs (x : Test N m → Bool) (choice : Fin k → Fin m) : Finset (PartPair N) :=
  Finset.univ.filter fun p => x (testFor N m choice p) = false

/-- Part pairs whose selected test is absent and still carries a penalty. -/
def retainedLoss (ignored : Finset (PartPair N)) (x : Test N m → Bool)
    (choice : Fin k → Fin m) : Finset (PartPair N) :=
  lostPartPairs x choice \ ignored

@[simp] theorem mem_retainedLoss {ignored : Finset (PartPair N)} {x : Test N m → Bool}
    {choice : Fin k → Fin m} {p : PartPair N} :
    p ∈ retainedLoss ignored x choice ↔ p ∉ ignored ∧ x (testFor N m choice p) = false := by
  simp [retainedLoss, lostPartPairs, and_comm]

noncomputable def retainedPenalty (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin M) : ℝ :=
  ∑ p : PartPair N, (retainedTestWeight j ignored base scale x (testFor N M choice p) - base)

theorem retained_cover_score (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) (choice : Fin k → Fin M)
    (reads : ∀ e, b (B.mark e) = fill (pairs N M) choice (signal e)) :
    weightedScore (retainedBoardWeight B j ignored base scale x) (point b) =
      base*(B.q : ℝ) + retainedPenalty j ignored base scale x choice := by
  classical
  let excess : Test N M → ℝ := fun e => retainedTestWeight j ignored base scale x e - base
  have selected : (selectedCoordinates b).card = B.q :=
    (card_selected_eq_of_perfect B.board b valid).trans (B.balanced 0)
  have total : (∑ v, point b v) = (B.q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have selectedTests : Finset.univ.filter (fun e => b (B.mark e) = true) =
      Finset.univ.map (testFor N M choice) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, reads]
    change positive N M choice e = true ↔ ∃ p, testFor N M choice p = e
    constructor
    · intro used
      exact ⟨e.1, ((positive_iff_testFor N M choice e).mp used).symm⟩
    · rintro ⟨p,rfl⟩
      exact (positive_iff_testFor N M choice _).mpr rfl
  have sumExcess : (∑ e, excess e * point b (B.mark e)) = retainedPenalty j ignored base scale x choice := by
    unfold retainedPenalty
    simp only [point, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, selectedTests, Finset.sum_map]
  have weights : retainedBoardWeight B j ignored base scale x =
      fun v => base + (markedZeroProjection B.mark v).elim id excess :=
    funext (retainedBoardWeight_as_penalty B j ignored base scale x)
  calc
    _ = base*(∑ v, point b v) +
        weightedScore (fun v => (markedZeroProjection B.mark v).elim id excess) (point b) := by
      rw [weights]
      simp only [weightedScore, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [total, projected_zero_marked_score, sumExcess]

private theorem embed_testFor (j : Fin k → (Fin m ↪ Fin M)) (choice : Fin k → Fin m) (p : PartPair N) :
    embedTests N j (testFor N m choice p) = testFor N M (fun i => j i (choice i)) p := rfl

private theorem retained_penalty_at_embed (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (e : Test N m) (kept : e.1 ∉ ignored) :
    retainedTestWeight j ignored base scale x (embedTests N j e) - base = scale*bitValue (!(x e)) := by
  rw [retainedTestWeight_at_embed j ignored base scale x e kept, minimumProbe]
  ring

theorem retained_penalty_embed (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin m) :
    retainedPenalty j ignored base scale x (fun i => j i (choice i)) =
      scale*((retainedLoss ignored x choice).card : ℝ) := by
  classical
  have card_as_sum : (∑ p, if p ∈ retainedLoss ignored x choice then (1 : ℝ) else 0) =
      ((retainedLoss ignored x choice).card : ℝ) := by
    rw [← Finset.sum_filter]
    have filtered : Finset.univ.filter (fun p => p ∈ retainedLoss ignored x choice) =
        retainedLoss ignored x choice := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [filtered]
    simp
  rw [retainedPenalty, ← card_as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases skipped : p ∈ ignored
  · rw [retainedTestWeight_ignored j ignored base scale x (testFor N M _ p) skipped]
    simp [skipped]
  · rw [← embed_testFor, retained_penalty_at_embed j ignored base scale x _ skipped]
    cases bit : x (testFor N m choice p) <;> simp [bitValue, skipped, bit]

/-- Repair a wide choice by inverting coordinates in the image and filling the rest. -/
theorem retained_penalty_repair (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (default : Fin m) (scaleNonneg : 0 ≤ scale)
    (wide : Fin k → Fin M) : ∃ choice : Fin k → Fin m,
      scale*((retainedLoss ignored x choice).card : ℝ) ≤ retainedPenalty j ignored base scale x wide := by
  classical
  let compact : Fin k → Fin m := fun i =>
    if hit : ∃ a, j i a = wide i then Classical.choose hit else default
  have recovered (i : Fin k) (a : Fin m) (maps : j i a = wide i) : compact i = a := by
    have hit : ∃ b, j i b = wide i := ⟨a,maps⟩
    change (if hit : ∃ b, j i b = wide i then Classical.choose hit else default) = a
    rw [dite_eq_left hit]
    exact (j i).injective ((Classical.choose_spec hit).trans maps.symm)
  refine ⟨compact, ?_⟩
  rw [← retained_penalty_embed j ignored base scale x compact]
  unfold retainedPenalty
  apply Finset.sum_le_sum
  intro p _
  by_cases skipped : p ∈ ignored
  · rw [retainedTestWeight_ignored j ignored base scale x (testFor N M (fun i => j i (compact i)) p) skipped,
        retainedTestWeight_ignored j ignored base scale x (testFor N M wide p) skipped]
  · by_cases mapped : ∃ e, embedTests N j e = testFor N M wide p
    · obtain ⟨e, same⟩ := mapped
      have part : e.1 = p := congrArg (fun t : Test N M => t.1) same
      subst p
      have left : j e.1.val.1 e.2.1 = wide e.1.val.1 := congrArg (fun t : Test N M => t.2.1) same
      have right : j e.1.val.2 e.2.2 = wide e.1.val.2 := congrArg (fun t : Test N M => t.2.2) same
      have compactTest : testFor N m compact e.1 = e :=
        Prod.ext rfl (Prod.ext (recovered _ _ left) (recovered _ _ right))
      rw [← embed_testFor, compactTest, same]
    · rw [← embed_testFor, retained_penalty_at_embed j ignored base scale x _ skipped,
        retainedTestWeight_unmapped j ignored base scale x (testFor N M wide p) skipped mapped]
      have excess : base + scale - base = scale := by ring
      rw [excess]
      cases x (testFor N m compact p) <;> simp [bitValue, scaleNonneg]

theorem retained_score_embed (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin m) :
    ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) =
        base*(B.q : ℝ) + scale*((retainedLoss ignored x choice).card : ℝ) := by
  obtain ⟨b, valid, reads⟩ := B.lifts (fun i => j i (choice i))
  exact ⟨b, valid, (retained_cover_score B j ignored base scale x b valid _ reads).trans
    (congrArg (fun p : ℝ => base*(B.q : ℝ) + p) (retained_penalty_embed j ignored base scale x choice))⟩

theorem retained_score_repair (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (mPos : 0 < m)
    (scaleNonneg : 0 ≤ scale) (b : ↥B.board → Bool) (valid : Satisfies b (perfectCNF B.board)) :
    ∃ choice : Fin k → Fin m, base*(B.q : ℝ) + scale*((retainedLoss ignored x choice).card : ℝ) ≤
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) := by
  obtain ⟨wide, reads⟩ := B.reads b valid
  obtain ⟨choice, repair⟩ := retained_penalty_repair j ignored base scale x ⟨0,mPos⟩ scaleNonneg wide
  refine ⟨choice, ?_⟩
  rw [retained_cover_score B j ignored base scale x b valid wide reads]
  exact add_le_add le_rfl repair

theorem retained_score_zero (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool)
    (yes : Feasible (pairs N m) x) : ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) = base*(B.q : ℝ) := by
  obtain ⟨choice, feasible⟩ := yes
  obtain ⟨b, valid, score⟩ := retained_score_embed B j ignored base scale x choice
  have empty : retainedLoss ignored x choice = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hit
    have present : x (testFor N m choice p) = true := feasible _ rfl rfl
    simp [present] at hit
  exact ⟨b, valid, by simp [score, empty]⟩

private theorem lost_tests_card_le (ignored : Finset (PartPair N)) (x : Test N m → Bool)
    (choice : Fin k → Fin m) : (lostTests (pairs N m) x choice).card ≤
      (retainedLoss ignored x choice).card + ignored.card := by
  have image : lostTests (pairs N m) x choice = (lostPartPairs x choice).map (testFor N m choice) := by
    ext e
    simp only [mem_lostTests, lostPartPairs, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨used, absent⟩
      have same := (positive_iff_testFor N m choice e).mp used
      exact ⟨e.1, same ▸ absent, same.symm⟩
    · rintro ⟨p, absent, rfl⟩
      exact ⟨(positive_iff_testFor N m choice _).mpr rfl, absent⟩
  rw [image, Finset.card_map, ← Finset.card_sdiff_add_card_inter (lostPartPairs x choice) ignored]
  exact add_le_add le_rfl (Finset.card_le_card Finset.inter_subset_right)

theorem retained_score_lower {N : Fin (2*c) → Finset (Fin c)}
    (B : PartiteMarkedBoard (pairs N M) h) (j : Fin (2*c) → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (mPos : 0 < m)
    (scaleNonneg : 0 ≤ scale) (cPos : 0 < c) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) (no : ColorObstruction (pairs N m) c x) :
    base*(B.q : ℝ) + scale*((c - ignored.card : ℕ) : ℝ) ≤
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) := by
  obtain ⟨choice, repair⟩ := retained_score_repair B j ignored base scale x mPos scaleNonneg b valid
  have needed := color_lostTests_lower (pairs N m) x choice no cPos
  rw [balanced_color_deficit cPos] at needed
  have losses : c ≤ (lostTests (pairs N m) x choice).card := by exact_mod_cast needed
  have kept : c - ignored.card ≤ (retainedLoss ignored x choice).card := by
    have allowance := lost_tests_card_le ignored x choice
    omega
  have keptReal : ((c - ignored.card : ℕ) : ℝ) ≤ ((retainedLoss ignored x choice).card : ℝ) := by
    exact_mod_cast kept
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left keptReal scaleNonneg)).trans repair

end PEqualNP.SparsePartite.Collision
