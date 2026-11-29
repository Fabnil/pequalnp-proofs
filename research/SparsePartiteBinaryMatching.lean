import SignedBinaryMaxGates

/-!
# Sparse partite clique restrictions on binary perfect 3DM boards

Choose one of m vertices in each of k parts with sequential prefix clauses.
For every variable edge add a bit that records whether both endpoints were
chosen. All other cross-part edges are fixed to present. The 3-CNF has
2km+k+u variables and k(9m+2)+7u literal occurrences for u variable edges.
The marked triples read exactly the required variable edges.

This gives a balanced degree-three perfect 3DM board with the chosen girth
cutoff and at most 294 * 2^h * (11km+3k+8u) rows. Disjoint copies transfer a
lower bound for the restricted clique function to approximation on binary
weights, including the maximum-gate count for arbitrary signed constants.
-/
namespace PEqualNP.SparsePartite.OneHot

open PEqualNP.MonotoneMatching.Cardinality
  (Holds holds_append holds_cons literal_exists_cons prefixCount
    prefixCount_succ prefixCount_last_eq_card literalCount literalCount_append)

variable {A : Type*} {m : Nat}

private def stepClauses (prev pick next : A) : List (List (A × Bool)) :=
  [[(prev, false), (next, true)], [(pick, false), (next, true)],
    [(next, false), (prev, true), (pick, true)], [(prev, false), (pick, false)]]

/-- The prefix starts false, ends true, and only a previously false prefix may advance. -/
def clauses (pick : Fin m → A) (seen : Fin (m+1) → A) : List (List (A × Bool)) :=
  [[(seen 0, false)], [(seen (Fin.last m), true)]] ++
    (List.finRange m).flatMap (fun i => stepClauses (seen i.castSucc) (pick i) (seen i.succ))

private def bitValue (b : Bool) : Nat := if b then 1 else 0

private theorem bitValue_injective : Function.Injective bitValue := by
  intro b c same
  cases b <;> cases c <;> simp_all [bitValue]

private theorem holds_step (Y : A → Bool) (prev pick next : A) :
    Holds Y (stepClauses prev pick next) ↔
      bitValue (Y next) = bitValue (Y prev) + bitValue (Y pick) := by
  simp only [stepClauses, holds_cons, literal_exists_cons]
  cases hprev : Y prev <;> cases hpick : Y pick <;> cases hnext : Y next <;>
    simp_all [Holds, bitValue]

private theorem holds_conditions (Y : A → Bool) (pick : Fin m → A) (seen : Fin (m+1) → A) :
    Holds Y (clauses pick seen) ↔ Y (seen 0) = false ∧ Y (seen (Fin.last m)) = true ∧
      ∀ j : Fin m, bitValue (Y (seen j.succ)) =
        bitValue (Y (seen j.castSucc)) + bitValue (Y (pick j)) := by
  have ends : Holds Y [[(seen 0, false)], [(seen (Fin.last m), true)]] ↔
      Y (seen 0) = false ∧ Y (seen (Fin.last m)) = true := by
    simp [Holds]
  have steps : Holds Y ((List.finRange m).flatMap
      (fun j => stepClauses (seen j.castSucc) (pick j) (seen j.succ))) ↔
      ∀ j : Fin m, bitValue (Y (seen j.succ)) =
        bitValue (Y (seen j.castSucc)) + bitValue (Y (pick j)) := by
    constructor
    · intro sat j
      apply (holds_step Y _ _ _).mp
      intro C hit
      exact sat C (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hit⟩)
    · intro step C hit
      obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp hit
      exact (holds_step Y _ _ _).mpr (step j) C mem
  rw [clauses, holds_append, ends, steps, and_assoc]

private theorem decide_step (i j : Fin m) :
    bitValue (decide (i.val < j.succ.val)) =
      bitValue (decide (i.val < j.castSucc.val)) + bitValue (decide (j = i)) := by
  simp only [bitValue, decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  split <;> split <;> split <;> omega

theorem holds_iff (Y : A → Bool) (pick : Fin m → A) (seen : Fin (m+1) → A) :
    Holds Y (clauses pick seen) ↔ ∃ i : Fin m,
      (∀ j, Y (pick j) = decide (j = i)) ∧
      (∀ p : Fin (m+1), Y (seen p) = decide (i.val < p.val)) := by
  rw [holds_conditions]
  constructor
  · rintro ⟨start, finish, steps⟩
    have count_prefix (p : Fin (m+1)) : bitValue (Y (seen p)) = prefixCount Y pick p := by
      induction p using Fin.induction with
      | zero => simp [start, bitValue]
      | succ j ih => rw [steps j, ih, prefixCount_succ, bitValue]
    let chosen := Finset.univ.filter (fun j : Fin m => Y (pick j) = true)
    have one : chosen.card = 1 := by
      change ((Finset.univ : Finset (Fin m)).filter (fun j => Y (pick j) = true)).card = 1
      rw [← prefixCount_last_eq_card Y pick, ← count_prefix (Fin.last m), finish]
      rfl
    obtain ⟨i, singleton⟩ := Finset.card_eq_one.mp one
    have exactPick (j : Fin m) : Y (pick j) = decide (j = i) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      have same : j ∈ chosen ↔ j ∈ ({i} : Finset (Fin m)) := by rw [singleton]
      simpa [chosen] using same
    refine ⟨i, exactPick, fun p => ?_⟩
    induction p using Fin.induction with
    | zero => simp [start]
    | succ j ih =>
      apply bitValue_injective
      rw [steps j, ih, exactPick j, decide_step i j]
  · rintro ⟨i, picks, prefixes⟩
    refine ⟨?_, ?_, fun j => ?_⟩
    · simpa using prefixes 0
    · simpa only [Fin.val_last, decide_eq_true i.isLt] using prefixes (Fin.last m)
    · simp only [prefixes, picks, decide_step]

private theorem steps_literal_count (pick : Fin m → A) (seen : Fin (m+1) → A)
    (js : List (Fin m)) :
    literalCount (js.flatMap (fun j => stepClauses (seen j.castSucc) (pick j) (seen j.succ))) =
      9*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, literalCount_append, ih]
    change 9 + 9*js.length = 9*(js.length+1)
    omega

theorem literal_count (pick : Fin m → A) (seen : Fin (m+1) → A) :
    ((clauses pick seen).map List.length).sum = 9*m+2 := by
  change literalCount (clauses pick seen) = _
  rw [clauses, literalCount_append, steps_literal_count, List.length_finRange]
  change 2 + 9*m = 9*m + 2
  omega

theorem clause_length_bounds (pick : Fin m → A) (seen : Fin (m+1) → A)
    (C : List (A × Bool)) (mem : C ∈ clauses pick seen) : 0 < C.length ∧ C.length ≤ 3 := by
  rcases List.mem_append.mp mem with endMem | stepMem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at endMem
    rcases endMem with same | same <;> subst C <;> norm_num
  · obtain ⟨j, _, hit⟩ := List.mem_flatMap.mp stepMem
    simp only [stepClauses, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with same | same | same | same <;> subst C <;> norm_num

theorem clause_length_le (pick : Fin m → A) (seen : Fin (m+1) → A)
    (C : List (A × Bool)) (mem : C ∈ clauses pick seen) : C.length ≤ 3 :=
  (clause_length_bounds pick seen C mem).2

end PEqualNP.SparsePartite.OneHot

namespace PEqualNP.SparsePartite

open PEqualNP.MonotoneMatching.Cardinality (Holds holds_append holds_cons literal_exists_cons)
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover (sourceCNF source_satisfies)
open PEqualNP.SparseTriples (Formula occurrences)

variable {k m : ℕ} {U : Type}

abbrev Vertex (k m : ℕ) := Fin k × Fin m
abbrev TestPairs (k m : ℕ) (U : Type) := U → Vertex k m × Vertex k m
abbrev Var (k m : ℕ) (U : Type) := Vertex k m ⊕ ((Fin k × Fin (m+1)) ⊕ U)

/-- Choose one vertex in each part and require every test edge between chosen
vertices to be present. All other cross-part edges are fixed to present. -/
def Feasible (pairs : TestPairs k m U) (x : U → Bool) : Prop :=
  ∃ choose : Fin k → Fin m, ∀ e,
    (pairs e).1.2 = choose (pairs e).1.1 → (pairs e).2.2 = choose (pairs e).2.1 → x e = true

noncomputable def decision (pairs : TestPairs k m U) (x : U → Bool) : Bool := by
  classical
  exact decide (Feasible pairs x)

@[simp] theorem decision_true (pairs : TestPairs k m U) (x : U → Bool) :
    decision pairs x = true ↔ Feasible pairs x := by
  classical
  simp [decision]

def pick (p : Fin k) (i : Fin m) : Var k m U := .inl (p,i)
def seen (p : Fin k) (j : Fin (m+1)) : Var k m U := .inr (.inl (p,j))
def signal (e : U) : Var k m U := .inr (.inr e)

private def testClauses (pairs : TestPairs k m U) (e : U) : List (List (Var k m U × Bool)) :=
  let l := pick (pairs e).1.1 (pairs e).1.2
  let r := pick (pairs e).2.1 (pairs e).2.2
  [[(signal e,false),(l,true)], [(signal e,false),(r,true)], [(l,false),(r,false),(signal e,true)]]

private theorem holds_testClauses (pairs : TestPairs k m U) (Y : Var k m U → Bool) (e : U) :
    Holds Y (testClauses pairs e) ↔
      Y (signal e) = (Y (pick (pairs e).1.1 (pairs e).1.2) && Y (pick (pairs e).2.1 (pairs e).2.2)) := by
  simp only [testClauses, holds_cons, literal_exists_cons]
  cases l : Y (pick (pairs e).1.1 (pairs e).1.2) <;>
    cases r : Y (pick (pairs e).2.1 (pairs e).2.2) <;> cases b : Y (signal e) <;> simp_all [Holds]

private def partClauses (p : Fin k) : List (List (Var k m U × Bool)) :=
  OneHot.clauses (pick p) (seen p)

private noncomputable def tests (U : Type) [Fintype U] : List U :=
  List.ofFn (fun i : Fin (Fintype.card U) => (Fintype.equivFin U).symm i)

private theorem mem_tests [Fintype U] (e : U) : e ∈ tests U := by
  apply List.mem_ofFn.mpr
  exact ⟨Fintype.equivFin U e, (Fintype.equivFin U).symm_apply_apply e⟩

noncomputable def clauses [Fintype U] (pairs : TestPairs k m U) : List (List (Var k m U × Bool)) :=
  (List.finRange k).flatMap partClauses ++ (tests U).flatMap (testClauses pairs)

private theorem holds_flatMap {X A : Type} (Y : A → Bool) (xs : List X)
    (f : X → List (List (A × Bool))) : Holds Y (xs.flatMap f) ↔ ∀ x ∈ xs, Holds Y (f x) := by
  constructor
  · intro holds x hx C hc
    exact holds C (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro holds C hc
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
    exact holds x hx C hc

/-- The selected vertices determine all prefix and test bits uniquely. -/
def fill (pairs : TestPairs k m U) (choose : Fin k → Fin m) : Var k m U → Bool
  | .inl (p,i) => decide (i = choose p)
  | .inr (.inl (p,j)) => decide ((choose p).val < j.val)
  | .inr (.inr e) => decide ((pairs e).1.2 = choose (pairs e).1.1) &&
      decide ((pairs e).2.2 = choose (pairs e).2.1)

theorem holds_iff_fill [Fintype U] (pairs : TestPairs k m U) (Y : Var k m U → Bool) :
    Holds Y (clauses pairs) ↔ ∃ choose : Fin k → Fin m, Y = fill pairs choose := by
  simp only [clauses, holds_append, holds_flatMap]
  constructor
  · rintro ⟨parts, edges⟩
    have choices (p : Fin k) := (OneHot.holds_iff Y (pick p) (seen p)).mp (parts p (by simp))
    choose choose config using choices
    refine ⟨choose, funext ?_⟩
    rintro (⟨p,i⟩ | (⟨p,j⟩ | e))
    · exact (config p).1 i
    · exact (config p).2 j
    · change Y (signal e) = _
      rw [(holds_testClauses pairs Y e).mp (edges e (mem_tests e)),
        (config (pairs e).1.1).1 (pairs e).1.2, (config (pairs e).2.1).1 (pairs e).2.2]
      rfl
  · rintro ⟨choose,rfl⟩
    refine ⟨?_, ?_⟩
    · intro p _
      exact (OneHot.holds_iff (fill pairs choose) (pick p) (seen p)).mpr
        ⟨choose p, fun _ => rfl, fun _ => rfl⟩
    · intro e _
      exact (holds_testClauses pairs _ e).mpr rfl

noncomputable def lengths [Fintype U] (pairs : TestPairs k m U) (i : Fin (clauses pairs).length) :
    ℕ := ((clauses pairs).get i).length

noncomputable def encode (k m : ℕ) (U : Type) [Fintype U] :
    Var k m U ≃ Fin (Fintype.card (Var k m U)) := Fintype.equivFin _

noncomputable def formula [Fintype U] (pairs : TestPairs k m U) :
    Formula (Fintype.card (Var k m U)) (clauses pairs).length (lengths pairs) :=
  fun i j =>
    let x := ((clauses pairs).get i).get j
    (encode k m U x.1, x.2)

noncomputable def markedVariable (k m : ℕ) (U : Type) [Fintype U] :
    U ↪ Fin (Fintype.card (Var k m U)) where
  toFun e := encode k m U (signal e)
  inj' := by
    intro e e' eq
    have same := (encode k m U).injective eq
    simpa [signal] using same

theorem source_holds_iff [Fintype U] (pairs : TestPairs k m U)
    (α : Fin (Fintype.card (Var k m U)) → Bool) :
    Satisfies α (sourceCNF (formula pairs)) ↔ Holds (α ∘ encode k m U) (clauses pairs) := by
  rw [source_satisfies]
  constructor
  · intro sat C hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j,hj⟩ := sat ⟨i,hi⟩
    exact ⟨_, List.getElem_mem j.isLt, hj⟩
  · intro sat i
    obtain ⟨x,hx,lit⟩ := sat ((clauses pairs).get i) (List.getElem_mem i.isLt)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j,hj⟩,lit⟩

/-- Reading just the marked test variables recovers the restricted clique input. -/
theorem source_with_marks_iff [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) :
    (∃ α, Satisfies α (sourceCNF (formula pairs)) ∧
      ∀ e, α (markedVariable k m U e) = true → x e = true) ↔ Feasible pairs x := by
  constructor
  · rintro ⟨α,sat,mark⟩
    obtain ⟨choose,fill_of⟩ := (holds_iff_fill pairs _).mp ((source_holds_iff pairs α).mp sat)
    refine ⟨choose, fun e hl hr => mark e ?_⟩
    change (α ∘ encode k m U) (signal e) = true
    rw [fill_of]
    simp [fill, signal, hl, hr]
  · rintro ⟨choose,accept⟩
    let α := fill pairs choose ∘ (encode k m U).symm
    have filled : α ∘ encode k m U = fill pairs choose := by
      funext v
      simp [α]
    refine ⟨α, (source_holds_iff pairs α).mpr ((holds_iff_fill pairs _).mpr ⟨choose, filled⟩), ?_⟩
    intro e mark
    change (α ∘ encode k m U) (signal e) = true at mark
    rw [filled] at mark
    have tests := Bool.and_eq_true_iff.mp mark
    exact accept e (of_decide_eq_true tests.1) (of_decide_eq_true tests.2)

private theorem flatMap_literal_count {X A : Type} (xs : List X) (f : X → List (List A))
    (n : ℕ) (count : ∀ x, ((f x).map List.length).sum = n) :
    ((xs.flatMap f).map List.length).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, count x, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem occurrence_count [Fintype U] (pairs : TestPairs k m U) :
    occurrences (lengths pairs) = k*(9*m+2)+7*Fintype.card U := by
  have sum_length : occurrences (lengths pairs) = ((clauses pairs).map List.length).sum := by
    unfold occurrences
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (clauses pairs) List.length
  rw [sum_length, clauses, List.map_append, List.sum_append,
    flatMap_literal_count _ (partClauses (m := m) (U := U)) _ (fun _ => OneHot.literal_count _ _),
    flatMap_literal_count _ (testClauses pairs) 7 (fun _ => rfl)]
  simp [tests, Nat.mul_comm]

theorem clause_width_bounds [Fintype U] (pairs : TestPairs k m U) (i : Fin (clauses pairs).length) :
    0 < lengths pairs i ∧ lengths pairs i ≤ 3 := by
  let C := (clauses pairs).get i
  have member : C ∈ clauses pairs := List.getElem_mem i.isLt
  change 0 < C.length ∧ C.length ≤ 3
  unfold clauses at member
  rcases List.mem_append.mp member with inPart | inTest
  · obtain ⟨p, _, row⟩ := List.mem_flatMap.mp inPart
    exact OneHot.clause_length_bounds (pick p) (seen p) C row
  · obtain ⟨e, _, row⟩ := List.mem_flatMap.mp inTest
    simp only [testClauses, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with eq | eq | eq <;> rw [eq] <;> norm_num

theorem variable_count (k m : ℕ) (U : Type) [Fintype U] :
    Fintype.card (Var k m U) = 2*k*m+k+Fintype.card U := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem slot_count [Fintype U] (pairs : TestPairs k m U) :
    Fintype.card (Var k m U)+occurrences (lengths pairs) = 11*k*m+3*k+8*Fintype.card U := by
  rw [variable_count, occurrence_count]
  ring

end PEqualNP.SparsePartite

namespace PEqualNP.SparsePartite

variable {k m : ℕ} {U : Type}

/-- Between distinct parts the only edge constraints are the nominated tests. -/
def adjacent (pairs : TestPairs k m U) (x : U → Bool) (a b : Vertex k m) : Prop :=
  a.1 ≠ b.1 ∧ ∀ e, (pairs e = (a,b) ∨ pairs e = (b,a)) → x e = true

/-- The decision predicate is exactly a clique of size k in the graph with
k parts, where the edges outside the test set are fixed across parts. -/
theorem feasible_iff_partite_clique (pairs : TestPairs k m U) (x : U → Bool)
    (cross : ∀ e, (pairs e).1.1 ≠ (pairs e).2.1) :
    Feasible pairs x ↔
      ∃ S : Finset (Vertex k m), S.card = k ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjacent pairs x a b := by
  classical
  constructor
  · rintro ⟨choice, accept⟩
    let vertices : Fin k ↪ Vertex k m := ⟨fun p => (p,choice p), fun _ _ eq => congrArg Prod.fst eq⟩
    let S := Finset.univ.map vertices
    refine ⟨S, by simp [S], ?_⟩
    intro a ha b hb different
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hb
    refine ⟨fun same => different (congrArg vertices same), ?_⟩
    intro e edge
    rcases edge with edge | edge <;> apply accept e <;> rw [edge] <;> rfl
  · rintro ⟨S, size, edges⟩
    have inj : Set.InjOn (fun v : Vertex k m => v.1) (S : Set (Vertex k m)) := by
      intro a ha b hb eq
      by_contra different
      exact (edges a ha b hb different).1 eq
    have full : S.image Prod.fst = Finset.univ := by
      apply (Finset.card_eq_iff_eq_univ (S.image Prod.fst)).mp
      rw [Finset.card_image_of_injOn inj, size, Fintype.card_fin]
    have covers (p : Fin k) : ∃ v ∈ S, v.1 = p :=
      Finset.mem_image.mp (by rw [full]; exact Finset.mem_univ p)
    choose vertex selected using covers
    refine ⟨fun p => (vertex p).2, fun e left right => ?_⟩
    have eqL : (pairs e).1 = vertex (pairs e).1.1 :=
      Prod.ext (selected (pairs e).1.1).2.symm left
    have eqR : (pairs e).2 = vertex (pairs e).2.1 :=
      Prod.ext (selected (pairs e).2.1).2.symm right
    have memL : (pairs e).1 ∈ S := eqL.symm ▸ (selected (pairs e).1.1).1
    have memR : (pairs e).2 ∈ S := eqR.symm ▸ (selected (pairs e).2.1).1
    have different : (pairs e).1 ≠ (pairs e).2 := fun eq => cross e (congrArg Prod.fst eq)
    exact (edges _ memL _ memR different).2 e (Or.inl (Prod.eta (pairs e)).symm)

end PEqualNP.SparsePartite

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.SparseDegree (count)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth
  (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)

variable {U V : Type}

private noncomputable def markedWires (mark : U ↪ V) (t : V) : Bool ⊕ U := by
  classical
  exact if h : ∃ e, mark e = t then .inr (Classical.choose h) else .inl true

private theorem markedWires_apply (mark : U ↪ V) (e : U) :
    markedWires mark (mark e) = .inr e := by
  have present : ∃ d, mark d = mark e := ⟨e, rfl⟩
  unfold markedWires
  rw [dite_eq_left present]
  exact congrArg Sum.inr (mark.injective (Classical.choose_spec present))

private theorem marked_permitted (mark : U ↪ V) (flags : V → Bool) (x : U → Bool) :
    (∀ t, flags t = true → enabled (markedWires mark) x t = true) ↔
      ∀ e, flags (mark e) = true → x e = true := by
  constructor
  · intro all e chosen
    simpa only [enabled, markedWires_apply, Sum.elim_inr] using all (mark e) chosen
  · intro onMarked t chosen
    by_cases present : ∃ e, mark e = t
    · obtain ⟨e, rfl⟩ := present
      simpa only [enabled, markedWires_apply, Sum.elim_inr] using onMarked e chosen
    · simp [enabled, markedWires, present]

/-- Selected marked variables require their input bits, with all other triples always enabled. -/
theorem marked_weight_board {v m : ℕ} {len : Fin m → ℕ}
    (F : Formula v m len) (mark : U ↪ Fin v) (vPos : 0 < v)
    (sat : Satisfiable (sourceCNF F)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (w : ↥B → Bool ⊕ U) (q : ℕ),
      v ≤ B.card ∧ B.card ≤ 294*2^h*(v+occurrences len) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ x : U → Bool, FullyEnabled B (enabled w x) ↔
        ∃ α, Satisfies α (sourceCNF F) ∧ ∀ e, α (mark e) = true → x e = true := by
  obtain ⟨α, satα⟩ := sat
  have sourceSat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have positive (j : Fin m) : 0 < len j := by
    obtain ⟨a, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v len + 3*s*count ∅ F
  have qpos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F sourceSat
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have size : B.card ≤ 294*2^h*(v+occurrences len) := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      B.card ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  let marked : U ↪ ↥B := ⟨fun e => tap hs K F (mark e),
    (tap_injective hs K F).comp mark.injective⟩
  have lower : v ≤ B.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (tap hs K F) (tap_injective hs K F)
  obtain ⟨someFlags, isCover, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨B, markedWires marked, q, lower, size,
    noShort_trim (coverBoard_long hs K F) (coverDemand s F),
    degree_trim _ _ (coverBoard_degree hs K F), ⟨someFlags, isCover⟩, qpos, balanced,
    fun x => ?_⟩
  constructor
  · rintro ⟨flags, valid, permitted⟩
    exact ⟨fun i => flags (tap hs K F i),
      perfect_reads_source_of_sat hs K F sourceSat flags valid,
      (marked_permitted marked flags x).mp permitted⟩
  · rintro ⟨Y, satY, permits⟩
    obtain ⟨flags, valid, reads⟩ := source_lifts_perfect hs K F Y satY
    refine ⟨flags, valid, (marked_permitted marked flags x).mpr (fun e chosen => ?_)⟩
    exact permits e ((reads (mark e)).symm.trans chosen)

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.ResolutionCover.BinaryWeights

open PerfectCover (Triple matchingCopies)
open Polytope (point)

private theorem marked_input_point {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) :
    MonotoneReal.inputWeights wires x = point (enabled wires x) := by
  funext t
  cases image : wires t <;> simp [MonotoneReal.inputWeights, MonotoneReal.projectInput,
    MonotoneReal.binary, MonotoneReal.bitValue, point, enabled, image]

/-- A monotone real lower bound transfers along a fixed marking of a perfect
matching board. Taking copies increases the admissible binary approximation error. -/
theorem marked_board_hardness {U : Type} (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (wires : ↥B → Bool ⊕ U)
    (f : (U → Bool) → Bool) (reads : ∀ x, FullyEnabled B (enabled wires x) ↔ f x = true)
    (r : ℕ) (ε : ℝ) (gap : 2 * ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s f → L ≤ s) :
    (∀ s (C : MonotoneReal.Circuit ↥(matchingCopies r B) s),
      Approximates (matchingCopies r B) (fun w => C.eval w C.output) ε → L ≤ s + 1) ∧
    (∀ s (C : ScaledMaxPlus.Circuit ↥(matchingCopies r B) s),
      ScaledMaxPlus.ApproximatesBinaryOptimization (matchingCopies r B) C ε →
        L ≤ 2 * (C.maximumGates.card + 1) *
          ((matchingCopies r B).card + C.maximumGates.card + 1) + 1) := by
  let B' := matchingCopies r B
  have realBound (s : ℕ) (C : MonotoneReal.Circuit ↥B' s)
      (approx : Approximates B' (fun w => C.eval w C.output) ε) : L ≤ s + 1 := by
    apply hard (s + 1)
    apply MonotoneReal.project_threshold_decides C (copyWires r B wires)
      ((r : ℝ) * (q : ℝ) - (r : ℝ) / 2) f
    intro x
    rw [marked_input_point]
    exact (copied_score_threshold r B q bank wires _ ε gap approx x).trans (reads x)
  refine ⟨realBound, ?_⟩
  intro s C approx
  obtain ⟨t, D, cost, same⟩ := ScaledMaxPlus.compress_to_monotone_real C
  have values : (fun w => D.eval w D.output) = (fun w => ScaledMaxPlus.eval C w C.output) :=
    funext same
  have approxD : Approximates B' (fun w => D.eval w D.output) ε := by
    rw [values]
    exact approx
  have budget : t ≤ 2 * (C.maximumGates.card + 1) *
      (B'.card + C.maximumGates.card + 1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Fintype.card_coe] using cost
  exact (realBound t D approxD).trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open PEqualNP.ResolutionCover.BinaryWeights (enabled FullyEnabled Approximates marked_weight_board
  copies_satisfiable marked_board_hardness)

variable {k m : ℕ} {U : Type} [Fintype U]

/-- A balanced high-girth board whose size is linear in the number of partite
vertices and variable edge tests before inserting the girth switches. -/
theorem sparse_partite_weight_board (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (w : ↥B → Bool ⊕ U) (q : ℕ),
      2*k*m+k+Fintype.card U ≤ B.card ∧
      B.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ x, FullyEnabled B (enabled w x) ↔ Feasible pairs x := by
  have all : Feasible pairs (fun _ => true) := ⟨fun _ => ⟨0,mPos⟩, fun _ _ _ => rfl⟩
  obtain ⟨α, valid, _⟩ := (source_with_marks_iff pairs (fun _ => true)).mpr all
  have positive : 0 < Fintype.card (Var k m U) := by
    rw [variable_count]
    omega
  obtain ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,reads⟩ :=
    marked_weight_board (formula pairs) (markedVariable k m U) positive ⟨α,valid⟩ h hTwo
  rw [variable_count] at lower
  rw [slot_count pairs] at upper
  exact ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,
    fun x => (reads x).trans (source_with_marks_iff pairs x)⟩

/-- The sparse restricted clique bound transfers to binary additive 3DM
optimization, including the number of maxima with signed constants. -/
theorem sparse_partite_binary_lower_bound (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s (decision pairs) → L ≤ s) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*(2*k*m+k+Fintype.card U) ≤ B.card ∧
      B.card ≤ r*(294*2^h*(11*k*m+3*k+8*Fintype.card U)) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ s (C : MonotoneReal.Circuit ↥B s), Approximates B (fun w => C.eval w C.output) ε → L ≤ s+1) ∧
      (∀ s (C : ScaledMaxPlus.Circuit ↥B s), ScaledMaxPlus.ApproximatesBinaryOptimization B C ε →
        L ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1)+1) := by
  obtain ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,reads⟩ :=
    sparse_partite_weight_board pairs kPos mPos h hTwo
  let A := matchingCopies r B
  have card : A.card = r*B.card := card_matchingCopies r B
  have sides (i : Fin 3) : (A.image (fun t => t i)).card = r*q := by
    change ((matchingCopies r B).image (fun t => t i)).card = r*q
    rw [card_matchingCopies_shore r B i, balanced i]
  have conclusion := marked_board_hardness B q (balanced 0) w (decision pairs)
    (fun x => (reads x).trans (decision_true pairs x).symm) r ε gap L hard
  exact ⟨A,r*q,card.symm ▸ Nat.mul_le_mul_left r lower, card.symm ▸ Nat.mul_le_mul_left r upper,
    noShort_matchingCopies r long, degree_matchingCopies r B degree, copies_satisfiable r B sat,
    Nat.mul_pos rPos qPos, sides, conclusion⟩

end PEqualNP.SparsePartite
