import SparseDisjointAssignment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

/-!
# Clique-coloring gap for binary-weight perfect 3DM

The clique board construction adapts the sparse encoding of L-meta-61134
and L-meta-61135 and the degree-three switch of L-meta-61145. The variables
of its CNF select `k` vertices, and the designated triple for each pair
is used precisely when both vertices are selected. Give a marked triple
its input edge bit and every other triple weight one. The score of a
perfect cover is its fixed cardinality minus the missing edges in the
chosen set. A `c`-coloring gives a missing-edge lower bound by counting
monochromatic pairs and applying Cauchy–Schwarz to the color class sizes.

An additive approximation on one balanced board therefore realizes a
promised real monotone separator after input specialization and one
threshold. Affine compression bounds its size in terms of the graph
edge count and the number of binary monotone gates outside affine regions.
The lower bound on the separator is supplied as a hypothesis. The final
parameter family fixes `n = t^28`, `k = t^23`, `c = t^4`.
-/

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge Selected IsClique)
open MonotoneReal (binary bitValue)
open scoped BigOperators

variable {n : ℕ}

def selectedEdges (S : Fin n → Bool) : Finset (Edge n) :=
  Finset.univ.filter fun e => S e.val.1 && S e.val.2

@[simp] theorem mem_selectedEdges {S : Fin n → Bool} {e : Edge n} :
    e ∈ selectedEdges S ↔ S e.val.1 = true ∧ S e.val.2 = true := by
  simp [selectedEdges]

noncomputable def score (w : Edge n → ℝ) (S : Fin n → Bool) : ℝ :=
  ∑ e, if S e.val.1 && S e.val.2 then w e else 0

theorem score_eq_sum (w : Edge n → ℝ) (S : Fin n → Bool) :
    score w S = ∑ e ∈ selectedEdges S, w e := by
  rw [selectedEdges, Finset.sum_filter, score]

noncomputable def cliqueScore (k : ℕ) : ℝ := (k.choose 2 : ℝ)

def Colored (c : ℕ) (x : Edge n → Bool) : Prop :=
  ∃ color : Fin n → Fin c, ∀ e, x e = true → color e.val.1 ≠ color e.val.2

def firstSelection (k : Fin (n+1)) (i : Fin n) : Bool := decide (i.val < k.val)

theorem firstSelection_card (k : Fin (n+1)) : (Selected (firstSelection k)).card = k.val := by
  have same : Selected (firstSelection k) = Finset.univ.filter (fun i : Fin n => i.val < k.val) := by
    ext i
    simp [Selected, firstSelection]
  rw [same, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ k.isLt)]

theorem selectedEdges_card (S : Fin n → Bool) : (selectedEdges S).card = (Selected S).card.choose 2 := by
  classical
  let dest : Edge n ↪ (Fin n × Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have same : (selectedEdges S).map dest = (Selected S ×ˢ Selected S).filter
      (fun ij => ij.1 < ij.2) := by
    ext ij
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨e, inside, eq⟩
      change e.val = ij at eq
      subst ij
      simpa only [Selected, Finset.mem_filter, Finset.mem_univ, true_and, mem_selectedEdges] using
        And.intro (mem_selectedEdges.mp inside) e.property
    · rintro ⟨inside, ord⟩
      refine ⟨⟨ij, ord⟩, ?_, rfl⟩
      simpa only [mem_selectedEdges, Selected, Finset.mem_filter, Finset.mem_univ, true_and] using inside
  rw [← Finset.card_map dest, same, Finset.card_product_filter_lt]

theorem edgeCard (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have selected : Selected (fun _ : Fin n => true) = Finset.univ := by simp [Selected]
  have edges : selectedEdges (fun _ : Fin n => true) = Finset.univ := by simp [selectedEdges]
  simpa only [edges, selected, Finset.card_univ, Fintype.card_fin] using
    selectedEdges_card (fun _ : Fin n => true)

theorem score_of_isClique {k : Fin (n+1)} {x : Edge n → Bool} {S : Fin n → Bool}
    (clique : IsClique k x S) : score (binary x) S = cliqueScore k.val := by
  rw [score_eq_sum]
  calc
    (∑ e ∈ selectedEdges S, binary x e) = ∑ _ ∈ selectedEdges S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e member => ?_
      obtain ⟨left, right⟩ := mem_selectedEdges.mp member
      simp [binary, bitValue, clique.2 e left right]
    _ = cliqueScore k.val := by simp [cliqueScore, selectedEdges_card, clique.1]

def missingEdges (x : Edge n → Bool) (S : Fin n → Bool) : Finset (Edge n) :=
  (selectedEdges S).filter fun e => x e = false

/-- Missing edges in a selected set are exactly its deficit from a clique. -/
theorem score_deficit_eq_missing (x : Edge n → Bool) (S : Fin n → Bool) :
    cliqueScore (Selected S).card - score (binary x) S = ((missingEdges x S).card : ℝ) := by
  calc
    cliqueScore (Selected S).card - score (binary x) S =
        ∑ e ∈ selectedEdges S, (1 - bitValue (x e)) := by
      simp [cliqueScore, score_eq_sum, Finset.sum_sub_distrib, binary, selectedEdges_card]
    _ = ∑ _ ∈ missingEdges x S, (1 : ℝ) := by
      rw [missingEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases x e <;> simp [bitValue]
    _ = _ := by simp

/-- Two-sided additive approximation of the maximum, with a feasible witness
for the upper comparison. -/
def Approximates (k : Fin (n+1)) (F : (Edge n → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ e, w e = 0 ∨ w e = 1) →
    (∀ S, (Selected S).card = k.val → score w S ≤ F w + ε) ∧
    ∃ S, (Selected S).card = k.val ∧ F w ≤ score w S + ε

end PEqualNP.ResolutionCover.CliqueValue

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge Selected)
open MonotoneReal (binary)
open scoped BigOperators

variable {n c k : ℕ}

private def colorSelection (S : Fin n → Bool) (color : Fin n → Fin c) (j : Fin c) :
    Fin n → Bool := fun i => S i && decide (color i = j)

private theorem selected_colorSelection (S : Fin n → Bool) (color : Fin n → Fin c) (j : Fin c) :
    Selected (colorSelection S color j) = (Selected S).filter (fun i => color i = j) := by
  ext i
  simp [Selected, colorSelection]

/-- A proper coloring forces a deficit from the number of edges of a clique. -/
theorem color_gap (x : Edge n → Bool) (S : Fin n → Bool) (colored : Colored c x)
    (chosen : (Selected S).card = k) (positive : 0 < c) :
    ((k : ℝ)^2 / (c : ℝ) - k) / 2 ≤ cliqueScore k - score (binary x) S := by
  obtain ⟨color, proper⟩ := colored
  let monochromatic := (selectedEdges S).filter (fun e => color e.val.1 = color e.val.2)
  let size : Fin c → ℝ := fun j => ((Selected (colorSelection S color j)).card : ℝ)
  have included : monochromatic ⊆ missingEdges x S := by
    intro e member
    obtain ⟨inside, same⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨inside, ?_⟩
    cases present : x e
    · rfl
    · exact (proper e present same).elim
  have fiber (j : Fin c) : (monochromatic.filter (fun e => color e.val.1 = j)) =
      selectedEdges (colorSelection S color j) := by
    ext e
    simp only [monochromatic, Finset.mem_filter, mem_selectedEdges, colorSelection,
      Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨left, right⟩, same⟩, here⟩
      exact ⟨⟨left, here⟩, ⟨right, same.symm.trans here⟩⟩
    · rintro ⟨⟨left, here⟩, ⟨right, there⟩⟩
      exact ⟨⟨⟨left, right⟩, here.trans there.symm⟩, here⟩
  have monoCard : monochromatic.card = ∑ j : Fin c, (Selected (colorSelection S color j)).card.choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge n => color e.val.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun j _ => by rw [fiber, selectedEdges_card])
  have total : (∑ j, size j) = (k : ℝ) := by
    have sumCards : (Selected S).card = ∑ j : Fin c, ((Selected S).filter (fun i => color i = j)).card :=
      Finset.card_eq_sum_card_fiberwise (f := color) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    rw [chosen] at sumCards
    simp only [size, selected_colorSelection]
    exact_mod_cast sumCards.symm
  have lower : (k : ℝ)^2 / (c : ℝ) ≤ ∑ j, (size j)^2 := by
    have cPositive : 0 < (c : ℝ) := by exact_mod_cast positive
    apply (div_le_iff₀ cPositive).mpr
    simpa only [total, Finset.card_univ, Fintype.card_fin, mul_comm] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin c))) (f := size))
  have exactMono : (monochromatic.card : ℝ) = ((∑ j, (size j)^2) - k) / 2 := by
    calc
      _ = ∑ j : Fin c, ((Selected (colorSelection S color j)).card.choose 2 : ℝ) := by
        exact_mod_cast monoCard
      _ = ∑ j : Fin c, ((size j)^2 - size j) / 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Nat.cast_choose_two ℝ]
        dsimp only [size]
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, total]
  have missingCard : (monochromatic.card : ℝ) ≤ (missingEdges x S).card := by
    exact_mod_cast Finset.card_le_card included
  have deficit : cliqueScore k - score (binary x) S = ((missingEdges x S).card : ℝ) := by
    simpa only [chosen] using score_deficit_eq_missing x S
  rw [deficit]
  linarith only [lower, exactMono, missingCard]

theorem color_cap (x : Edge n → Bool) (S : Fin n → Bool) (colored : Colored c x)
    (chosen : (Selected S).card = k) (positive : 0 < c) :
    score (binary x) S ≤ (k : ℝ)^2 * (1 - 1 / (c : ℝ)) / 2 := by
  have gap := color_gap x S colored chosen positive
  rw [cliqueScore, Nat.cast_choose_two ℝ] at gap
  calc
    _ ≤ (k : ℝ) * (k - 1) / 2 - ((k : ℝ)^2 / (c : ℝ) - k) / 2 := by
      linarith only [gap]
    _ = _ := by ring

end PEqualNP.ResolutionCover.CliqueValue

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

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge IsClique)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary bitValue)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_nonlinearGates)

variable {n h c s : ℕ} {k : Fin (n+1)}

/-- The guaranteed missing-edge count in any size-`k` selection of a
`c`-colorable graph, stated before rounding to an integer. -/
noncomputable def colorDeficit (k c : ℕ) : ℝ := ((k : ℝ)^2 / (c : ℝ) - k) / 2

/-- A promised separator has Boolean output on the two promises. Its
intermediate gates may compute any unary or binary nondecreasing real functions. -/
def RealSeparates (k : Fin (n+1)) (c budget : ℕ) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit (Edge n) t), t ≤ budget ∧
    (∀ x, (∃ S, IsClique k x S) → D.eval (binary x) D.output = 1) ∧
    (∀ x, Colored c x → D.eval (binary x) D.output = 0)

def RealLower (k : Fin (n+1)) (c L : ℕ) : Prop :=
  ∀ budget, RealSeparates k c budget → L ≤ budget

theorem projected_clique_color_caps (M : MarkedBoard k h)
    (F : (↥M.board → ℝ) → ℝ) (ε : ℝ) (cPos : 0 < c)
    (approx : BinaryWeights.Approximates M.board F ε) (x : Edge n → Bool) :
    let value := F (fun t => (markedWeightProjection M t).elim id (binary x))
    ((∃ S, IsClique k x S) → (M.q : ℝ) - ε ≤ value) ∧
    (Colored c x → value ≤ (M.q : ℝ) - colorDeficit k.val c + ε) := by
  have weights (e : Edge n) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := clique_approximates_of_board M F ε approx (binary x) weights
  constructor
  · rintro ⟨S, clique⟩
    have bound := lower S clique.1
    rw [score_of_isClique clique] at bound
    linarith only [bound]
  · intro colored
    obtain ⟨S, size, bound⟩ := upper
    have deficit : colorDeficit k.val c ≤ cliqueScore k.val - score (binary x) S :=
      color_gap x S colored size cPos
    linarith only [bound, deficit]

/-- Projecting the raw weights first makes the compilation budget depend on
the number of possible graph edges. Add one gate to threshold the output. -/
theorem clique_color_separator_of_board (M : MarkedBoard k h) (C : AffineMonotone.Circuit ↥M.board s)
    (ε : ℝ) (cPos : 0 < c) (gap : 2*ε < colorDeficit k.val c)
    (approx : BinaryWeights.Approximates M.board (fun w => AffineMonotone.eval C w C.output) ε) :
    RealSeparates k c (ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card+1) := by
  let σ := markedWeightProjection M
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card := by
    simpa only [C', edgeCard, specializeAffine_nonlinearGates] using size
  have projects (w : Edge n → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun t => (σ t).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  let θ := (M.q : ℝ) - colorDeficit k.val c / 2
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x clique
    have caps := projected_clique_color_caps M _ ε cPos approx x
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.1 clique, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have caps := projected_clique_color_caps M _ ε cPos approx x
    have below : D.eval (binary x) D.output < θ := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.2 colored, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

/-- One sparse, balanced 3DM board suffices for every error allowed by the
clique-coloring gap. The lower bound on the promised real separator is explicit. -/
theorem clique_color_degree_three_family (k : Fin (n+1)) (h c L : ℕ) (hTwo : 2 ≤ h) (cPos : 0 < c)
    (lower : RealLower k c L) :
    ∃ (B : Finset Triple) (q : ℕ),
      n.choose 2 ≤ B.card ∧ B.card ≤ 5880*2^h*(n+1)^2 ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ), 2*ε < colorDeficit k.val c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := clique_marked_weight_board k h hTwo
  have marks : n.choose 2 ≤ M.board.card := by
    simpa only [edgeCard, Fintype.card_coe] using Fintype.card_le_of_embedding M.mark
  exact ⟨M.board, M.q, marks, M.size, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced,
    fun _ C ε gap approx => lower _ (clique_color_separator_of_board M C ε cPos gap approx)⟩

end PEqualNP.ResolutionCover.CliqueValue

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)

def powerCliqueSize (t : ℕ) (tTwo : 2 ≤ t) : Fin (t^28+1) :=
  ⟨t^23, Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) (by decide))⟩

theorem power_clique_error_gap (t : ℕ) (tTwo : 2 ≤ t) (ε : ℝ) (error : 16*ε ≤ (t : ℝ)^42) :
    2*ε < colorDeficit (powerCliqueSize t tTwo).val (t^4) := by
  have tReal : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tTwo
  have tPos : (0 : ℝ) < t := by linarith
  change 2*ε < ((((t^23 : ℕ) : ℝ)^2 / ((t^4 : ℕ) : ℝ)) - ((t^23 : ℕ) : ℝ)) / 2
  push_cast
  have ratio : ((t : ℝ)^23)^2 / (t : ℝ)^4 = (t : ℝ)^42 := by
    rw [div_eq_iff (ne_of_gt (pow_pos tPos 4))]
    ring
  rw [ratio]
  have grow : (t : ℝ) ≤ (t : ℝ)^19 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (show 1 ≤ 19 by decide)
  have scale : 2*(t : ℝ)^23 ≤ (t : ℝ)^42 := by
    calc
      _ ≤ (t : ℝ)^19*(t : ℝ)^23 := mul_le_mul_of_nonneg_right (tReal.trans grow) (by positivity)
      _ = _ := by rw [← pow_add]
  have positive : (0 : ℝ) < (t : ℝ)^42 := pow_pos tPos _
  linarith only [scale, positive, error]

/-- An explicit polynomial parameter family whose fixed-girth boards of
quadratic size tolerate a `3/4` power of their triple count as additive error. -/
theorem power_clique_degree_three_family (t h L : ℕ) (tTwo : 2 ≤ t) (hTwo : 2 ≤ h)
    (lower : RealLower (powerCliqueSize t tTwo) (t^4) L) :
    ∃ (B : Finset Triple) (q : ℕ),
      (t^28).choose 2 ≤ B.card ∧ B.card ≤ 5880*2^h*(t^28+1)^2 ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ), 16*ε ≤ (t : ℝ)^42 →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget ((t^28).choose 2) C.nonlinearGates.card+1 := by
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balance, bound⟩ :=
    clique_color_degree_three_family (powerCliqueSize t tTwo) h (t^4) L hTwo
      (Nat.pow_pos (by omega)) lower
  exact ⟨B, q, marks, size, girth, degree, sat, qPos, balance, fun s C ε error approx =>
    bound s C ε (power_clique_error_gap t tTwo ε error) approx⟩

end PEqualNP.ResolutionCover.CliqueValue
