import SparsePartiteBinaryMatching

namespace PEqualNP.ResolutionCover.BinaryWeights

open scoped BigOperators
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore selectedCoordinates)

variable {U V : Type}

/-- Give each marked row its input weight and each unmarked row weight one. -/
noncomputable def markedOneProjection (mark : U ↪ V) (t : V) : ℝ ⊕ U := by
  classical
  exact if hit : ∃ e, mark e = t then .inr (Classical.choose hit) else .inl 1

@[simp] theorem markedOneProjection_at_mark (mark : U ↪ V) (e : U) :
    markedOneProjection mark (mark e) = .inr e := by
  unfold markedOneProjection
  have hit : ∃ e', mark e' = mark e := ⟨e, rfl⟩
  rw [dite_eq_left hit]
  exact congrArg Sum.inr (mark.injective (Classical.choose_spec hit))

theorem markedOneProjection_binary (mark : U ↪ V) (w : U → ℝ)
    (binary : ∀ e, w e = 0 ∨ w e = 1) (t : V) :
    (markedOneProjection mark t).elim id w = 0 ∨ (markedOneProjection mark t).elim id w = 1 := by
  unfold markedOneProjection
  split
  · exact binary _
  · exact Or.inr rfl

private theorem sum_loss_on_marks [Fintype U] [Fintype V] (mark : U ↪ V)
    (w : U → ℝ) (b : V → Bool) :
    (∑ t, (1 - (markedOneProjection mark t).elim id w) * point b t) =
      ∑ e, (1 - w e) * point b (mark e) := by
  classical
  calc
    _ = ∑ t ∈ Finset.univ.map mark, (1 - (markedOneProjection mark t).elim id w) * point b t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ outside
      have missed : ¬ ∃ e, mark e = t := by
        rintro ⟨e, eq⟩
        exact outside (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, eq⟩)
      simp [markedOneProjection, missed]
    _ = _ := by simp only [Finset.sum_map, markedOneProjection_at_mark, Sum.elim_inr]

/-- A perfect cover has one row per label in the first part and loses weight
only at marks whose input weight is below one. -/
theorem projected_marked_score [Fintype U] {B : Finset Triple} (mark : U ↪ ↥B) (q : ℕ)
    (balance : (B.image (fun t => t 0)).card = q) (w : U → ℝ) (b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) :
    weightedScore (fun t => (markedOneProjection mark t).elim id w) (point b) =
      (q : ℝ) - ∑ e, (1 - w e) * point b (mark e) := by
  have selected : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b valid).trans balance
  have total : (∑ t, point b t) = (q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have loss := sum_loss_on_marks mark w b
  unfold weightedScore
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at loss ⊢
  linarith only [total, loss]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open scoped BigOperators
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover
open PEqualNP.ResolutionCover.PerfectCover
  (Triple perfectCNF trimBoard trim_subset noShort_trim degree_trim incident requiredLabels
   mem_requiredLabels card_requiredLabels tap tap_injective trim_full_of_source_sat
   perfect_reads_source_of_sat source_lifts_perfect)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_long coverBoard_degree)
open PEqualNP.ResolutionCover.BinaryWeights (markedOneProjection projected_marked_score)
open PEqualNP.ResolutionCover.Polytope (point weightedScore)
open PEqualNP.SparseTriples (occurrences slots budget)
open PEqualNP.SparseDegree (count)

variable {k m : ℕ} {U : Type} [Fintype U]

/-- A perfect-cover board records one selected vertex in each part and the
truth value of every test with both endpoints selected. -/
structure PartiteMarkedBoard (pairs : TestPairs k m U) (h : ℕ) where
  board : Finset Triple
  mark : U ↪ ↥board
  q : ℕ
  lower : 2*k*m+k+Fintype.card U ≤ board.card
  size : board.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U)
  girth : NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  satisfiable : Satisfiable (perfectCNF board)
  qPos : 0 < q
  balanced : ∀ i : Fin 3, (board.image (fun t => t i)).card = q
  reads : ∀ b : ↥board → Bool, Satisfies b (perfectCNF board) →
    ∃ choose : Fin k → Fin m, ∀ e : U, b (mark e) = fill pairs choose (signal e)
  lifts : ∀ choose : Fin k → Fin m, ∃ b : ↥board → Bool, Satisfies b (perfectCNF board) ∧
    ∀ e : U, b (mark e) = fill pairs choose (signal e)

private theorem partite_fill_source (pairs : TestPairs k m U) (choose : Fin k → Fin m) :
    Satisfies (fill pairs choose ∘ (encode k m U).symm) (sourceCNF (formula pairs)) := by
  apply (source_holds_iff pairs _).mpr
  apply (holds_iff_fill pairs _).mpr
  refine ⟨choose, ?_⟩
  funext x
  simp

theorem sparse_partite_marked_board (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h : ℕ) (hTwo : 2 ≤ h) : Nonempty (PartiteMarkedBoard pairs h) := by
  let v := Fintype.card (Var k m U)
  let F := formula pairs
  let α := fill pairs (fun _ => ⟨0, mPos⟩) ∘ (encode k m U).symm
  have satα : Satisfies α (sourceCNF F) := partite_fill_source pairs _
  have sat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have positive (j : Fin (clauses pairs).length) : 0 < lengths pairs j := (clause_width_bounds pairs j).1
  have vPos : 0 < v := by
    change 0 < Fintype.card (Var k m U)
    rw [variable_count]
    omega
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v (lengths pairs) + 3*s*count ∅ F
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
  have size : B.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6*(v+occurrences (lengths pairs)) := PEqualNP.SparseTriples.board_card ∅ F
    have width : v + occurrences (lengths pairs) = 11*k*m+3*k+8*Fintype.card U := slot_count pairs
    calc
      B.card ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences (lengths pairs))) := Nat.mul_le_mul switchBound raw
      _ = _ := by rw [width]; ring
  have lower : 2*k*m+k+Fintype.card U ≤ B.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe, variable_count] using
      Fintype.card_le_of_injective (tap hs K F) (tap_injective hs K F)
  let mark : U ↪ ↥B := ⟨fun e => tap hs K F (markedVariable k m U e),
    (tap_injective hs K F).comp (markedVariable k m U).injective⟩
  obtain ⟨someFlags, valid, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨{ board := B, q := q, mark := mark, lower := lower, size := size
            girth := noShort_trim (coverBoard_long hs K F) (coverDemand s F)
            degree := degree_trim _ _ (coverBoard_degree hs K F)
            satisfiable := ⟨someFlags, valid⟩, qPos := qPos, balanced := balanced
            reads := ?_, lifts := ?_ }⟩
  · intro b cover
    let Y : Fin v → Bool := fun i => b (tap hs K F i)
    have sound : Satisfies Y (sourceCNF F) := perfect_reads_source_of_sat hs K F sat b cover
    obtain ⟨choose, exactFill⟩ := (holds_iff_fill pairs _).mp ((source_holds_iff pairs Y).mp sound)
    exact ⟨choose, fun e => congrFun exactFill (signal e)⟩
  · intro choose
    let Y := fill pairs choose ∘ (encode k m U).symm
    obtain ⟨b, cover, read⟩ := source_lifts_perfect hs K F Y (partite_fill_source pairs choose)
    refine ⟨b, cover, fun e => ?_⟩
    change b (tap hs K F (encode k m U (signal e))) = _
    simpa only [Y, Function.comp_apply, Equiv.symm_apply_apply] using read (encode k m U (signal e))

variable {pairs : TestPairs k m U} {h : ℕ}

theorem partite_projected_score (M : PartiteMarkedBoard pairs h) (w : U → ℝ)
    (b : ↥M.board → Bool) (valid : Satisfies b (perfectCNF M.board))
    (choose : Fin k → Fin m) (reads : ∀ e : U, b (M.mark e) = fill pairs choose (signal e)) :
    weightedScore (fun t => (markedOneProjection M.mark t).elim id w) (point b) =
      (M.q : ℝ) - ∑ e, (if fill pairs choose (signal e) then 1-w e else 0) := by
  rw [projected_marked_score M.mark M.q (M.balanced 0) w b valid]
  apply congrArg (fun x : ℝ => (M.q : ℝ) - x)
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [point, reads e, mul_ite]

end PEqualNP.SparsePartite
