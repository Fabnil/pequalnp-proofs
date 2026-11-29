import CliqueColorRobustMatching
import Mathlib.Data.Nat.Log

/-!
# A sparse partite color gap for binary-weight perfect 3DM

One variable edge is tested on each pair of vertices whose parts have a
possible common color. Cross-part pairs outside the test set are fixed
to present. The sparse one-hot CNF records the selected variable edges
on distinct marked triples. A binary projected cover score is its size
minus the number of absent marked edges among the selected vertices.
In a list coloring each monochromatic pair of selected vertices gives
a distinct absent mark, so the color gap survives this reduction.

Input specialization makes the exact affine compression budget depend
on the number of variable edges. The lower bound on real monotone
separation for the list system is supplied as a hypothesis. The final
theorem instantiates the transfer at logarithmic incidence girth with
explicit polynomial bounds on the board size and admissible error.
-/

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

namespace PEqualNP.SparsePartite

open PEqualNP.MonotoneMatching (Edge Selected)
open PEqualNP.ResolutionCover
open MonotoneReal (binary bitValue)
open scoped BigOperators

variable {k m c : ℕ} {U : Type}

/-- A coloring witnesses a negative instance when every monochromatic
cross-part pair has an absent marked edge. -/
def ColorObstruction (pairs : TestPairs k m U) (c : ℕ) (x : U → Bool) : Prop :=
  ∃ color : Vertex k m → Fin c,
    ∀ (i j : Fin k) (a b : Fin m), i < j → color (i,a) = color (j,b) →
      ∃ e : U, pairs e = ((i,a),(j,b)) ∧ x e = false

def lostTests [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) (choose : Fin k → Fin m) : Finset U :=
  Finset.univ.filter fun e => fill pairs choose (signal e) = true ∧ x e = false

@[simp] theorem mem_lostTests [Fintype U] {pairs : TestPairs k m U} {x : U → Bool}
    {choose : Fin k → Fin m} {e : U} :
    e ∈ lostTests pairs x choose ↔ fill pairs choose (signal e) = true ∧ x e = false := by
  simp [lostTests]

theorem sum_lostTests [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) (choose : Fin k → Fin m) :
    (∑ e, if fill pairs choose (signal e) then (1 - binary x e) else 0) =
      ((lostTests pairs x choose).card : ℝ) := by
  calc
    _ = ∑ _ ∈ lostTests pairs x choose, (1 : ℝ) := by
      rw [lostTests, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases chosen : fill pairs choose (signal e) <;> cases bit : x e <;> simp_all [binary, bitValue]
    _ = _ := by simp

theorem feasible_lostTests_zero [Fintype U] (pairs : TestPairs k m U) (x : U → Bool)
    (yes : Feasible pairs x) : ∃ choose, (lostTests pairs x choose).card = 0 := by
  obtain ⟨choose, uses⟩ := yes
  refine ⟨choose, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro e member
  obtain ⟨chosen, absent⟩ := mem_lostTests.mp member
  have both : (pairs e).1.2 = choose (pairs e).1.1 ∧ (pairs e).2.2 = choose (pairs e).2.1 := by
    simpa [fill, signal] using chosen
  have present := uses e both.1 both.2
  simp [present] at absent

private def monochromaticPairs (color : Fin k → Fin c) : Finset (Edge k) :=
  Finset.univ.filter fun e => color e.val.1 = color e.val.2

private theorem monochromaticPairs_count (color : Fin k → Fin c) (cPos : 0 < c) :
    CliqueValue.colorDeficit k c ≤ ((monochromaticPairs color).card : ℝ) := by
  let graph : Edge k → Bool := fun e => decide (color e.val.1 ≠ color e.val.2)
  let all : Fin k → Bool := fun _ => true
  let n := Fin.last k
  have size : (Selected all).card = n.val := by simp [Selected, all, n]
  have proper : CliqueValue.Colored c graph := ⟨color, fun _ hit => of_decide_eq_true hit⟩
  have missing : CliqueValue.missingEdges graph all = monochromaticPairs color := by
    ext e
    simp [CliqueValue.missingEdges, all, graph, monochromaticPairs]
  have count := CliqueValue.score_deficit_eq_missing graph all
  rw [size, missing] at count
  have gap := CliqueValue.color_gap graph all proper size cPos
  rw [count] at gap
  exact gap

/-- Distinct monochromatic pairs of selected parts force distinct lost marked inputs. -/
theorem color_lostTests_lower [Fintype U] (pairs : TestPairs k m U) (x : U → Bool)
    (choose : Fin k → Fin m) (colored : ColorObstruction pairs c x) (cPos : 0 < c) :
    CliqueValue.colorDeficit k c ≤ ((lostTests pairs x choose).card : ℝ) := by
  classical
  obtain ⟨color, obstruction⟩ := colored
  let χ := fun i => color (i,choose i)
  let S := monochromaticPairs χ
  have witness (p : ↥S) : ∃ e : U,
      pairs e = ((p.val.val.1,choose p.val.val.1),(p.val.val.2,choose p.val.val.2)) ∧
      e ∈ lostTests pairs x choose := by
    have same : χ p.val.val.1 = χ p.val.val.2 := by
      exact (Finset.mem_filter.mp p.property).2
    obtain ⟨e, endpoints, bit⟩ := obstruction p.val.val.1 p.val.val.2
      (choose p.val.val.1) (choose p.val.val.2) p.val.property same
    exact ⟨e, endpoints, mem_lostTests.mpr ⟨by simp [fill, signal, endpoints], bit⟩⟩
  choose read correct using witness
  let image : ↥S → ↥(lostTests pairs x choose) := fun p => ⟨read p, (correct p).2⟩
  have injective : Function.Injective image := by
    intro p q eq
    have reads : read p = read q := congrArg Subtype.val eq
    have endpoints := (correct p).1.symm.trans ((congrArg pairs reads).trans (correct q).1)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun edge => edge.1.1) endpoints) (congrArg (fun edge => edge.2.1) endpoints)
  have count : S.card ≤ (lostTests pairs x choose).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective image injective
  exact (monochromaticPairs_count χ cPos).trans (by exact_mod_cast count)

end PEqualNP.SparsePartite

namespace PEqualNP.SparsePartite.Collision

variable {k c : ℕ}

/-- A variable part pair has a common possible color. -/
abbrev PartPair (N : Fin k → Finset (Fin c)) :=
  {p : Fin k × Fin k // p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2)}

def collisionPairCount (N : Fin k → Finset (Fin c)) : ℕ :=
  ((Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p => p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))).card

abbrev Test (N : Fin k → Finset (Fin c)) (m : ℕ) :=
  PartPair N × (Fin m × Fin m)

theorem card_test (N : Fin k → Finset (Fin c)) (m : ℕ) :
    Fintype.card (Test N m) = collisionPairCount N * m * m := by
  have partCard : Fintype.card (PartPair N) = collisionPairCount N := by
    exact Fintype.card_subtype (fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))
  simp only [Test, Fintype.card_prod, partCard, Fintype.card_fin, Nat.mul_assoc]

def pairs (N : Fin k → Finset (Fin c)) (m : ℕ) : TestPairs k m (Test N m) :=
  fun e => ((e.1.val.1,e.2.1),(e.1.val.2,e.2.2))

theorem pairs_injective (N : Fin k → Finset (Fin c)) (m : ℕ) :
    Function.Injective (pairs N m) := by
  intro e f same
  have leftPart : e.1.val.1 = f.1.val.1 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.1.1) same
  have rightPart : e.1.val.2 = f.1.val.2 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.2.1) same
  have leftIndex : e.2.1 = f.2.1 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.1.2) same
  have rightIndex : e.2.2 = f.2.2 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.2.2) same
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext leftPart rightPart
  · exact Prod.ext leftIndex rightIndex

def negative (N : Fin k → Finset (Fin c)) (m : ℕ) (color : Vertex k m → Fin c) :
    Test N m → Bool :=
  fun e => decide (color (pairs N m e).1 ≠ color (pairs N m e).2)

theorem negative_false_iff (N : Fin k → Finset (Fin c)) (m : ℕ)
    (color : Vertex k m → Fin c) (e : Test N m) :
    negative N m color e = false ↔ color (pairs N m e).1 = color (pairs N m e).2 := by
  simp [negative]

/-- A cross-part pair of equal colors is tested and disabled. -/
theorem negative_obstruction (N : Fin k → Finset (Fin c)) (m : ℕ)
    (color : Vertex k m → Fin c) (lists : ∀ i a, color (i,a) ∈ N i) :
    ColorObstruction (pairs N m) c (negative N m color) := by
  refine ⟨color, ?_⟩
  intro i j a b earlier equal
  have intersects : ¬ Disjoint (N i) (N j) := by
    intro separate
    have inRight := lists j b
    rw [← equal] at inRight
    exact (Finset.disjoint_left.mp separate) (lists i a) inRight
  let e : Test N m := (⟨(i,j),earlier,intersects⟩,(a,b))
  exact ⟨e, rfl, (negative_false_iff N m color e).mpr equal⟩

def positive (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    Test N m → Bool :=
  fun e => fill (pairs N m) choose (signal e)

theorem positive_true_iff (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (e : Test N m) :
    positive N m choose e = true ↔
      (pairs N m e).1.2 = choose (pairs N m e).1.1 ∧
      (pairs N m e).2.2 = choose (pairs N m e).2.1 := by
  simp [positive, fill, signal]

theorem positive_feasible (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    Feasible (pairs N m) (positive N m choose) :=
  ⟨choose, fun e left right => (positive_true_iff N m choose e).mpr ⟨left,right⟩⟩

theorem positive_decision (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    decision (pairs N m) (positive N m choose) = true :=
  (decision_true (pairs N m) (positive N m choose)).mpr (positive_feasible N m choose)

/-- A distinguishing test edge identifies two selected vertices of the same color. -/
theorem collision_of_answers (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (color : Vertex k m → Fin c) (e : Test N m)
    (yes : positive N m choose e = true) (no : negative N m color e = false) :
    color (e.1.val.1,choose e.1.val.1) = color (e.1.val.2,choose e.1.val.2) := by
  obtain ⟨left, right⟩ := (positive_true_iff N m choose e).mp yes
  change e.2.1 = choose e.1.val.1 at left
  change e.2.2 = choose e.1.val.2 at right
  have equal := (negative_false_iff N m color e).mp no
  change color (e.1.val.1,e.2.1) = color (e.1.val.2,e.2.2) at equal
  simpa only [left, right] using equal

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open Polytope (weightedScore point)
open MonotoneReal (binary bitValue)
open BinaryWeights (markedOneProjection markedOneProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k m c h s : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

/-- Real monotone circuits may have any output outside the two promises. -/
def RealColorSeparates (pairs : TestPairs k m U) (c budget : ℕ) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit U t), t ≤ budget ∧
    (∀ x, Feasible pairs x → D.eval (binary x) D.output = 1) ∧
    (∀ x, ColorObstruction pairs c x → D.eval (binary x) D.output = 0)

def RealColorLower (pairs : TestPairs k m U) (c L : ℕ) : Prop :=
  ∀ budget, RealColorSeparates pairs c budget → L ≤ budget

theorem projected_partite_color_caps (M : PartiteMarkedBoard pairs h)
    (F : (↥M.board → ℝ) → ℝ) (ε : ℝ) (cPos : 0 < c)
    (approx : BinaryWeights.Approximates M.board F ε) (x : U → Bool) :
    let value := F (fun v => (markedOneProjection M.mark v).elim id (binary x))
    (Feasible pairs x → (M.q : ℝ) - ε ≤ value) ∧
    (ColorObstruction pairs c x → value ≤ (M.q : ℝ) - CliqueValue.colorDeficit k c + ε) := by
  let w : ↥M.board → ℝ := fun v => (markedOneProjection M.mark v).elim id (binary x)
  have binaryWeights (e : U) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedOneProjection_binary M.mark (binary x) binaryWeights)
  have coverScore (b : ↥M.board → Bool) (valid : ProofComplexity.Satisfies b (perfectCNF M.board))
      (choice : Fin k → Fin m) (reads : ∀ e, b (M.mark e) = fill pairs choice (signal e)) :
      weightedScore w (point b) = (M.q : ℝ) - ((lostTests pairs x choice).card : ℝ) := by
    dsimp only [w]
    rw [partite_projected_score M (binary x) b valid choice reads, sum_lostTests]
  change (Feasible pairs x → (M.q : ℝ)-ε ≤ F w) ∧
    (ColorObstruction pairs c x → F w ≤ (M.q : ℝ)-CliqueValue.colorDeficit k c+ε)
  constructor
  · intro feasible
    obtain ⟨choice, none⟩ := feasible_lostTests_zero pairs x feasible
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := lower b valid
    rw [coverScore b valid choice reads, none, Nat.cast_zero, sub_zero] at bound
    linarith only [bound]
  · intro colored
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [coverScore b valid choice reads] at bound
    have loss := color_lostTests_lower pairs x choice colored cPos
    linarith only [bound, loss]

/-- Specialization removes all unmarked input coordinates before affine
compression. One more gate suffices for the score threshold. -/
theorem partite_color_separator_of_board (M : PartiteMarkedBoard pairs h) (C : AffineMonotone.Circuit ↥M.board s)
    (ε : ℝ) (cPos : 0 < c) (gap : 2*ε < CliqueValue.colorDeficit k c)
    (approx : BinaryWeights.Approximates M.board (fun w => AffineMonotone.eval C w C.output) ε) :
    RealColorSeparates pairs c (ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+1) := by
  let σ := markedOneProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projects (w : U → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun v => (σ v).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  let θ := (M.q : ℝ) - CliqueValue.colorDeficit k c / 2
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have caps := projected_partite_color_caps M _ ε cPos approx x
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.1 feasible, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have caps := projected_partite_color_caps M _ ε cPos approx x
    have below : D.eval (binary x) D.output < θ := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.2 colored, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

/-- The sparse partite board transports a color gap using only the marked tests. -/
theorem sparse_partite_color_family (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h c L : ℕ) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : RealColorLower pairs c L) :
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+Fintype.card U ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        2*ε < CliqueValue.colorDeficit k c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := sparse_partite_marked_board pairs kPos mPos h hTwo
  exact ⟨M.board, M.q, M.lower, M.size, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced,
    fun _ C ε gap approx => lower _ (partite_color_separator_of_board M C ε cPos gap approx)⟩

end PEqualNP.SparsePartite

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary)

variable {k c : ℕ}

/-- Separation on the pointers and list colorings used by the lifting reduction. -/
def ListSeparates (N : Fin k → Finset (Fin c)) (m budget : ℕ) : Prop :=
  ∃ (t : ℕ) (C : MonotoneReal.Circuit (Test N m) t), t ≤ budget ∧
    (∀ choose : Fin k → Fin m, C.eval (binary (positive N m choose)) C.output = 1) ∧
    ∀ color : Vertex k m → Fin c, (∀ i a, color (i,a) ∈ N i) →
      C.eval (binary (negative N m color)) C.output = 0

def ListLower (N : Fin k → Finset (Fin c)) (m L : ℕ) : Prop :=
  ∀ budget, ListSeparates N m budget → L ≤ budget

theorem list_lower_of_color_separator (N : Fin k → Finset (Fin c)) (m L : ℕ)
    (lower : ListLower N m L) : RealColorLower (pairs N m) c L := by
  intro budget separator
  obtain ⟨t, C, within, yes, no⟩ := separator
  exact lower budget ⟨t, C, within, fun choice => yes _ (positive_feasible N m choice),
    fun color lists => no _ (negative_obstruction N m color lists)⟩

theorem collision_color_family (N : Fin k → Finset (Fin c)) (m h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        2*ε < CliqueValue.colorDeficit k c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  simpa only [card_test] using sparse_partite_color_family (pairs N m) kPos mPos h c L
    hTwo cPos (list_lower_of_color_separator N m L lower)

theorem partite_power_error_gap (t : ℕ) (tFour : 4 ≤ t) (ε : ℝ) (error : 8*ε ≤ (t : ℝ)^34) :
    2*ε < CliqueValue.colorDeficit (t^19) (t^4) := by
  have tReal : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tFour
  have tPos : (0 : ℝ) < t := by linarith
  unfold CliqueValue.colorDeficit
  push_cast
  have ratio : ((t : ℝ)^19)^2 / (t : ℝ)^4 = (t : ℝ)^34 := by
    rw [div_eq_iff (ne_of_gt (pow_pos tPos 4))]
    ring
  rw [ratio]
  have grow : (t : ℝ) ≤ (t : ℝ)^15 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (show 1 ≤ 15 by decide)
  have scale : 4*(t : ℝ)^19 ≤ (t : ℝ)^34 := by
    calc
      _ ≤ (t : ℝ)^15*(t : ℝ)^19 := mul_le_mul_of_nonneg_right (tReal.trans grow) (by positivity)
      _ = _ := by rw [← pow_add]
  have positive : (0 : ℝ) < (t : ℝ)^34 := pow_pos tPos _
  linarith only [error, scale, positive]

/-- Specialize the transfer to polynomial parameters and logarithmic
incidence girth. The list system supplies the collision-count bound and
the promised separator lower bound. -/
theorem collision_power_family (t d L : ℕ) (tFour : 4 ≤ t) (dPos : 0 < d)
    (N : Fin (t^19) → Finset (Fin (t^4))) (few : collisionPairCount N ≤ t^34*d^2)
    (lower : ListLower N (t^5) L) :
    let u := collisionPairCount N*t^5*t^5
    ∃ (B : Finset Triple) (q : ℕ),
      2*t^19*t^5+t^19+u ≤ B.card ∧ B.card ≤ 6468*t^45*d^2 ∧ NoShort (Nat.log 2 t) B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        8*ε ≤ (t : ℝ)^34 →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  have tPos : 0 < t := by omega
  have hTwo : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (b := 2) (by decide) tFour
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balanced, bound⟩ :=
    collision_color_family N (t^5) (Nat.log 2 t) L
      (Nat.pow_pos tPos) (Nat.pow_pos tPos) hTwo (Nat.pow_pos tPos) lower
  let u := collisionPairCount N*t^5*t^5
  have inc : u ≤ t^44*d^2 := by
    calc
      u ≤ (t^34*d^2)*t^5*t^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)
      _ = t^44*d^2 := by ring
  have factor : t^44 ≤ t^44*d^2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t^44) (Nat.pow_pos (n := 2) dPos)
  have entrance : t^19*t^5 ≤ t^44*d^2 := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right tPos (by decide : 19+5 ≤ 44)).trans factor
  have overhead : t^19 ≤ t^44*d^2 :=
    (Nat.pow_le_pow_right tPos (by decide : 19 ≤ 44)).trans factor
  have terms : 11*t^19*t^5+3*t^19+8*u ≤ 22*(t^44*d^2) := by
    rw [Nat.mul_assoc 11]
    omega
  have scale : 2^(Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 (by omega)
  have overall : B.card ≤ 6468*t^45*d^2 := by
    calc
      B.card ≤ 294*2^(Nat.log 2 t)*(11*t^19*t^5+3*t^19+8*u) := size
      _ ≤ (294*t)*(22*(t^44*d^2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 294 scale) terms
      _ = _ := by ring
  exact ⟨B,q,marks,overall,girth,degree,sat,qPos,balanced, fun s C ε error approx =>
    bound s C ε (partite_power_error_gap t tFour ε error) approx⟩

end PEqualNP.SparsePartite.Collision
