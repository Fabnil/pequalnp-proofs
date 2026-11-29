import CliqueOptimum

namespace PEqualNP.ResolutionCover.CliqueValue

open scoped BigOperators
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.MonotoneMatching (Edge Selected)
open PEqualNP.MonotoneMatching.CliqueFormula (Var encode used selected clauses lengths formula fill)
open PEqualNP.SparseTriples (slots budget)
open PEqualNP.SparseDegree (count)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_long coverBoard_degree)
open PerfectCover (Triple perfectCNF trimBoard trim_subset noShort_trim degree_trim incident
  requiredLabels mem_requiredLabels card_requiredLabels tap tap_injective trim_full_of_source_sat
  perfect_reads_source_of_sat source_lifts_perfect)
open Polytope (point weightedScore selectedCoordinates)

variable {n h : ℕ} {k : Fin (n+1)}

/-- Covers of a balanced board record the induced edges of a size-`k` vertex selection. -/
structure MarkedBoard (k : Fin (n+1)) (h : ℕ) where
  board : Finset Triple
  mark : Edge n ↪ ↥board
  q : ℕ
  size : board.card ≤ 5880*2^h*(n+1)^2
  girth : NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  satisfiable : Satisfiable (perfectCNF board)
  qPos : 0 < q
  balanced : ∀ i : Fin 3, (board.image (fun t => t i)).card = q
  reads : ∀ flags : ↥board → Bool, Satisfies flags (perfectCNF board) →
    ∃ S : Fin n → Bool, (Selected S).card = k.val ∧
      ∀ e : Edge n, flags (mark e) = (S e.val.1 && S e.val.2)
  lifts : ∀ S : Fin n → Bool, (Selected S).card = k.val →
    ∃ flags : ↥board → Bool, Satisfies flags (perfectCNF board) ∧
      ∀ e : Edge n, flags (mark e) = (S e.val.1 && S e.val.2)

private theorem source_holds_iff (k : Fin (n+1)) (Y : Fin (Fintype.card (Var n)) → Bool) :
    Satisfies Y (sourceCNF (formula n k)) ↔
      PEqualNP.MonotoneMatching.Cardinality.Holds (Y ∘ encode n) (clauses n k) := by
  exact ⟨fun sat => (PEqualNP.MonotoneMatching.CliqueFormula.sat_iff k (fun _ => false) Y).mp
    ⟨by simp, (source_satisfies _ _).mp sat⟩,
    fun hold => (source_satisfies _ _).mpr
      ((PEqualNP.MonotoneMatching.CliqueFormula.sat_iff k (fun _ => false) Y).mpr hold).2⟩

private theorem fill_source (k : Fin (n+1)) (S : Fin n → Bool) (size : (Selected S).card = k.val) :
    Satisfies (fill S ∘ (encode n).symm) (sourceCNF (formula n k)) := by
  apply (source_holds_iff k _).mpr
  have same : (fill S ∘ (encode n).symm) ∘ encode n = fill S := by
    funext v
    simp
  rw [same]
  exact PEqualNP.MonotoneMatching.CliqueFormula.fill_holds S size

/-- The board construction underlying the clique test also exposes every selected edge. -/
theorem clique_marked_weight_board (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    Nonempty (MarkedBoard k h) := by
  classical
  let v := Fintype.card (Var n)
  let F := formula n k
  let α := fill (firstSelection k) ∘ (encode n).symm
  have satα : Satisfies α (sourceCNF F) := fill_source k (firstSelection k) (firstSelection_card k)
  have sat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have positive (j : Fin (clauses n k).length) : 0 < lengths n k j := by
    obtain ⟨i, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v (lengths n k) + 3*s*count ∅ F
  have vPos : 0 < v := by
    dsimp only [v]
    simp only [Var, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    positivity
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F sat
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have size : B.card ≤ 5880*2^h*(n+1)^2 := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6 * slots v (lengths n k) := PEqualNP.SparseTriples.board_card ∅ F
    have rowBound : count ∅ F ≤ 6*(20*(n+1)^2) :=
      raw.trans (Nat.mul_le_mul_left 6 (PEqualNP.MonotoneMatching.CliqueFormula.slots_le n k))
    calc
      B.card ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(20*(n+1)^2)) := Nat.mul_le_mul switchBound rowBound
      _ = _ := by ring
  let mark : Edge n ↪ ↥B :=
    ⟨fun e => tap hs K F (encode n (used e)), fun e d eq => by
      have same := (encode n).injective (tap_injective hs K F eq)
      simpa [used] using same⟩
  obtain ⟨someFlags, cover, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨{ board := B, mark := mark, q := q, size := size
            girth := noShort_trim (coverBoard_long hs K F) (coverDemand s F)
            degree := degree_trim _ _ (coverBoard_degree hs K F)
            satisfiable := ⟨someFlags, cover⟩, qPos := qPos, balanced := balanced
            reads := ?_, lifts := ?_ }⟩
  · intro flags valid
    let Y : Fin v → Bool := fun i => flags (tap hs K F i)
    have source : Satisfies Y (sourceCNF F) := perfect_reads_source_of_sat hs K F sat flags valid
    have hold := (source_holds_iff k Y).mp source
    let S := (Y ∘ encode n) ∘ selected
    refine ⟨S, PEqualNP.MonotoneMatching.CliqueFormula.holds_size hold, ?_⟩
    intro e
    exact ((PEqualNP.MonotoneMatching.CliqueFormula.holds_clauses k _).mp hold).2.2 e
  · intro S card
    let Y := fill S ∘ (encode n).symm
    obtain ⟨flags, valid, read⟩ := source_lifts_perfect hs K F Y (fill_source k S card)
    refine ⟨flags, valid, fun e => ?_⟩
    change flags (tap hs K F (encode n (used e))) = _
    simpa only [Y, Function.comp_apply, Equiv.symm_apply_apply, fill, used] using read (encode n (used e))

/-- The board objective uses the graph weight at a marked row and one elsewhere. -/
noncomputable def markedWeightProjection (M : MarkedBoard k h) (t : ↥M.board) : ℝ ⊕ Edge n := by
  classical
  exact if found : ∃ e, M.mark e = t then .inr (Classical.choose found) else .inl 1

@[simp] theorem markedWeightProjection_mark (M : MarkedBoard k h) (e : Edge n) :
    markedWeightProjection M (M.mark e) = .inr e := by
  unfold markedWeightProjection
  have hit : ∃ e', M.mark e' = M.mark e := ⟨e, rfl⟩
  rw [dite_eq_left hit]
  exact congrArg Sum.inr (M.mark.injective (Classical.choose_spec hit))

theorem markedWeightProjection_binary (M : MarkedBoard k h) (w : Edge n → ℝ)
    (binary : ∀ e, w e = 0 ∨ w e = 1) (t : ↥M.board) :
    (markedWeightProjection M t).elim id w = 0 ∨ (markedWeightProjection M t).elim id w = 1 := by
  unfold markedWeightProjection
  split
  · exact binary _
  · exact Or.inr rfl

private theorem missing_on_marks (M : MarkedBoard k h) (w : Edge n → ℝ) (b : ↥M.board → Bool) :
    (∑ t, (1 - (markedWeightProjection M t).elim id w) * point b t) =
      ∑ e, (1 - w e) * point b (M.mark e) := by
  classical
  calc
    _ = ∑ t ∈ Finset.univ.map M.mark, (1 - (markedWeightProjection M t).elim id w) * point b t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ outside
      have missed : ¬ ∃ e, M.mark e = t := by
        rintro ⟨e, same⟩
        exact outside (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, same⟩)
      simp [markedWeightProjection, missed]
    _ = _ := by simp only [Finset.sum_map, markedWeightProjection_mark, Sum.elim_inr]

/-- The projected board score loses precisely the deficit from a complete graph on `S`. -/
theorem projected_cover_score (M : MarkedBoard k h) (w : Edge n → ℝ)
    (b : ↥M.board → Bool) (valid : Satisfies b (perfectCNF M.board))
    (S : Fin n → Bool) (size : (Selected S).card = k.val)
    (reads : ∀ e : Edge n, b (M.mark e) = (S e.val.1 && S e.val.2)) :
    weightedScore (fun t => (markedWeightProjection M t).elim id w) (point b) =
      (M.q : ℝ) - (cliqueScore k.val - score w S) := by
  have chosen : (selectedCoordinates b).card = M.q := (card_selected_eq_of_perfect M.board b valid).trans (M.balanced 0)
  have total : (∑ t, point b t) = (M.q : ℝ) := by
    rw [← chosen]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have lost : (∑ t, (1 - (markedWeightProjection M t).elim id w) * point b t) =
      score (fun e => 1 - w e) S := by
    rw [missing_on_marks, score]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [point, reads e, mul_ite]
  have deficit : score (fun e => 1 - w e) S = cliqueScore k.val - score w S := by
    simp [score_eq_sum, Finset.sum_sub_distrib, cliqueScore, selectedEdges_card, size]
  unfold weightedScore
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at lost
  linarith only [lost, total, deficit]

theorem clique_approximates_of_board (M : MarkedBoard k h) (F : (↥M.board → ℝ) → ℝ) (ε : ℝ)
    (approx : BinaryWeights.Approximates M.board F ε) :
    Approximates k (fun w => F (fun t => (markedWeightProjection M t).elim id w) - (M.q : ℝ) + cliqueScore k.val) ε := by
  intro w binary
  let projected := fun t => (markedWeightProjection M t).elim id w
  obtain ⟨lower, b, valid, upper⟩ := approx projected (markedWeightProjection_binary M w binary)
  constructor
  · intro S card
    obtain ⟨flags, good, reads⟩ := M.lifts S card
    have value := projected_cover_score M w flags good S card reads
    have bound := lower flags good
    linarith only [value, bound]
  · obtain ⟨S, card, reads⟩ := M.reads b valid
    refine ⟨S, card, ?_⟩
    have value := projected_cover_score M w b valid S card reads
    linarith only [value, upper]

end PEqualNP.ResolutionCover.CliqueValue
