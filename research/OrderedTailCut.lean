import OrderedCutFromWitness
import OrderedWitnessCut

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedTailCut

open OrderedCutBlock
open OrderedCutFromWitness
open OrderedWitnessCut (clearLayer clearLayer_drop_witness clearLayer_finish)

/-- An existential over the witnesses still to be tested. -/
def tailExists (tests : List Bool) (j : ℕ) : Bool :=
  (tests.drop j).any id

theorem tailExists_true_iff (tests : List Bool) (j : ℕ) :
    tailExists tests j = true ↔ ∃ i : Fin tests.length, j ≤ i.val ∧ tests[i.val] = true := by
  rw [tailExists, List.any_eq_true]
  constructor
  · rintro ⟨b, member, accepted⟩
    change b = true at accepted
    subst b
    obtain ⟨offset, inDrop, value⟩ := List.mem_iff_getElem.mp member
    have inTests : j + offset < tests.length := by
      simp only [List.length_drop] at inDrop
      omega
    exact ⟨⟨j + offset, inTests⟩, Nat.le_add_right _ _, by simpa only [List.getElem_drop] using value⟩
  · rintro ⟨i, lower, accepted⟩
    have inDrop : i.val - j < (tests.drop j).length := by
      simp only [List.length_drop]
      have upper := i.isLt
      omega
    have index : j + (i.val - j) = i.val := by omega
    exact ⟨true, List.mem_iff_getElem.mpr ⟨i.val - j, inDrop, by
      simpa only [List.getElem_drop, index] using accepted⟩, rfl⟩

/-- States zero and one have the tail-controlled labels. -/
def activeLabel (hit : Bool) : Label :=
  if hit then low else onlyZero

@[simp] theorem activeLabel_one (hit : Bool) : activeLabel hit (1 : State) = hit := by
  cases hit <;> decide

theorem activeLabel_word (hit : Bool) (x : LayeredWord 2) :
    activeLabel hit (decode x) = (!x 1 && (!x 0 || hit)) := by
  rw [← encode_decode x, decode_encode]
  generalize decode x = q
  cases hit <;> fin_cases q <;> decide

private theorem entry_step (hit : Bool) : Follows entry low (activeLabel hit) := by
  intro q
  cases hit <;> fin_cases q <;> decide

private theorem expose_step (hit : Bool) :
    Follows expose (activeLabel hit) (activeLabel hit) := by
  intro q
  cases hit <;> fin_cases q <;> decide

private theorem exit_step : Follows exit onlyZero low := by
  intro q
  fin_cases q <;> decide

private theorem first_stays (tests : List Bool) (f : Update)
    (occurs : f ∈ scan setBit tests ++ [expose]) :
    Follows f (activeLabel (tests.any id)) (activeLabel (tests.any id)) := by
  rcases List.mem_append.mp occurs with inside | last
  · obtain ⟨b, member, rfl⟩ := List.mem_map.mp inside
    cases b
    · intro q
      exact le_rfl
    · have someTest : tests.any id = true := List.any_eq_true.mpr ⟨true, member, rfl⟩
      rw [someTest]
      intro q
      fin_cases q <;> decide
  · simp only [List.mem_singleton] at last
    subst f
    exact expose_step _

/-- Constant labels can be reused along any list of compatible steps. -/
private def holdTrace (A : Label) : (acts : List Update) →
    (∀ f ∈ acts, Follows f A A) → Trace acts A A
  | [], _ => .nil A
  | f :: acts, legal =>
    .cons (legal f (by simp)) (holdTrace A acts (fun g hg => legal g (List.mem_cons_of_mem _ hg)))

private theorem holdTrace_layer (A : Label) (acts : List Update) (legal : ∀ f ∈ acts, Follows f A A)
    (i : Fin (acts.length + 1)) : (holdTrace A acts legal).layer i = A := by
  induction acts with
  | nil => rfl
  | cons f acts ih =>
    refine Fin.cases (motive := fun i => (holdTrace A (f :: acts) legal).layer i = A) ?_ ?_ i
    · rfl
    · intro j
      exact ih _ j

def firstTrace (tests : List Bool) : Trace (firstHalf tests) low (activeLabel (tests.any id)) :=
  .cons (entry_step _) (holdTrace _ _ (first_stays tests))

theorem firstTrace_layer (tests : List Bool) (i : Fin ((firstHalf tests).length + 1)) :
    (firstTrace tests).layer i = if i.val = 0 then low else activeLabel (tests.any id) := by
  refine Fin.cases (motive := fun i =>
    (firstTrace tests).layer i = if i.val = 0 then low else activeLabel (tests.any id)) ?_ ?_ i
  · simp
  · intro j
    change (holdTrace _ _ (first_stays tests)).layer j =
      if j.val + 1 = 0 then low else activeLabel (tests.any id)
    split
    · omega
    · exact holdTrace_layer _ _ _ j

private theorem clear_step (hit : Bool) (tests : List Bool) :
    Follows (if hit then clearBit else id)
      (activeLabel ((hit :: tests).any id)) (activeLabel (tests.any id)) := by
  cases hit
  · intro q
    exact le_rfl
  · simp only [List.any_cons, id_eq, Bool.true_or, ite_true]
    intro q
    cases tests.any id <;> fin_cases q <;> decide

/-- This trace computes only existential bits. It never selects a witness. -/
def clearTrace : (tests : List Bool) →
    Trace (scan clearBit tests) (activeLabel (tests.any id)) onlyZero
  | [] => .nil onlyZero
  | hit :: tests => .cons (clear_step hit tests) (clearTrace tests)

theorem clearTrace_layer (tests : List Bool) (i : Fin ((scan clearBit tests).length + 1)) :
    (clearTrace tests).layer i = activeLabel (tailExists tests i.val) := by
  induction tests with
  | nil => simp [clearTrace, Trace.layer, tailExists, activeLabel]
  | cons hit tests ih =>
    refine Fin.cases (motive := fun i =>
      (clearTrace (hit :: tests)).layer i = activeLabel (tailExists (hit :: tests) i.val)) ?_ ?_ i
    · rw [Trace.layer_zero]
      simp [tailExists]
    · intro j
      exact ih j

private theorem append_left_bound {left right : List Update} (i : Fin (left.length + 1)) :
    i.val < (left ++ right).length + 1 := by
  rw [List.length_append]
  have bound := i.isLt
  omega

private theorem append_right_bound {left right : List Update} (i : Fin (right.length + 1)) :
    left.length + i.val < (left ++ right).length + 1 := by
  rw [List.length_append]
  have bound := i.isLt
  omega

private theorem layer_append_left {left right : List Update} {A B C : Label}
    (head : Trace left A B) (tail : Trace right B C) (i : Fin (left.length + 1)) :
    (head.append tail).layer ⟨i.val, append_left_bound i⟩ = head.layer i := by
  induction head with
  | nil label =>
    have zero : i = 0 := Fin.eq_zero i
    subst i
    simp [Trace.append]
  | @cons acts f D E G step rest ih =>
    refine Fin.cases (motive := fun j =>
      ((Trace.cons step rest).append tail).layer
        ⟨j.val, append_left_bound j⟩ = (Trace.cons step rest).layer j) ?_ ?_ i
    · rfl
    · intro j
      let inner : Fin ((acts ++ right).length + 1) := ⟨j.val, append_left_bound (left := acts) j⟩
      have eq : (⟨j.succ.val, append_left_bound j.succ⟩ : Fin (((f :: acts) ++ right).length + 1)) =
          inner.succ := Fin.ext rfl
      rw [eq]
      exact ih tail j

private theorem layer_append_right {left right : List Update} {A B C : Label}
    (head : Trace left A B) (tail : Trace right B C) (i : Fin (right.length + 1)) :
    (head.append tail).layer ⟨left.length + i.val, append_right_bound i⟩ = tail.layer i := by
  induction head with
  | nil label =>
    change tail.layer ⟨0 + i.val, _⟩ = tail.layer i
    congr 1
    exact Fin.ext (by simp)
  | @cons acts f D E G step rest ih =>
    let inner : Fin ((acts ++ right).length + 1) :=
      ⟨acts.length + i.val, append_right_bound i⟩
    have eq : (⟨(f :: acts).length + i.val, append_right_bound i⟩
        : Fin (((f :: acts) ++ right).length + 1)) = inner.succ := by
      apply Fin.ext
      simp [inner]
      omega
    rw [eq]
    exact ih tail

def blockTrace (tests : List Bool) : Trace (block tests) low low :=
  (firstTrace tests).append ((clearTrace tests).append (Trace.single exit_step))

def blocksTrace : (all : List (List Bool)) → Trace (blocks all) low low
  | [] => .nil low
  | tests :: all => (blockTrace tests).append (blocksTrace all)

private theorem trace_valid {acts : List Update} (trace : Trace acts low low) :
    LayeredGraphCut (graph acts) (fun i word => trace.layer i (decode word)) := by
  constructor
  · intro word starts
    simpa [Trace.layer_zero, low, graph] using starts
  · intro word finishes
    simp only [Trace.layer_last, low, encode_decode]
    change word 1 = true at finishes
    simp [finishes]
  · intro i x y edge
    have next : acts[i.val] (decode x) = decode y := by
      exact of_decide_eq_true edge
    have le := trace.layer_step i (decode x)
    rwa [next] at le

/-- The same cut works for all blocks in the concatenated schedule. -/
def cut (all : List (List Bool)) (i : Fin ((blocks all).length + 1)) (word : LayeredWord 2) : Bool :=
  (blocksTrace all).layer i (decode word)

theorem cut_valid (all : List (List Bool)) : LayeredGraphCut (graph (blocks all)) (cut all) :=
  trace_valid (blocksTrace all)

theorem blockTrace_first (tests : List Bool) (i : Fin ((firstHalf tests).length + 1)) :
    (blockTrace tests).layer ⟨i.val, by simp [block]; have := i.isLt; omega⟩ =
      (if i.val = 0 then low else activeLabel (tests.any id)) := by
  exact (layer_append_left (firstTrace tests)
    ((clearTrace tests).append (Trace.single exit_step)) i).trans (firstTrace_layer tests i)

theorem blockTrace_clear (tests : List Bool) (i : Fin ((scan clearBit tests).length + 1)) :
    (blockTrace tests).layer
      ⟨(firstHalf tests).length + i.val, by
        simp [block, secondHalf]⟩ = activeLabel (tailExists tests i.val) := by
  let j : Fin ((secondHalf tests).length + 1) := ⟨i.val, by
    simp [secondHalf]⟩
  change ((firstTrace tests).append ((clearTrace tests).append (Trace.single exit_step))).layer
    ⟨(firstHalf tests).length + j.val, _⟩ = _
  exact (layer_append_right (firstTrace tests) ((clearTrace tests).append (Trace.single exit_step)) j).trans
    ((layer_append_left (clearTrace tests) (Trace.single exit_step) i).trans (clearTrace_layer tests i))

/-- A layer measured from the start of a selected block in the global schedule. -/
def blockLayer (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (i : Fin ((block tests).length + 1)) : Fin ((blocks (before ++ tests :: after)).length + 1) :=
  ⟨(blocks before).length + i.val, by
    have bound := i.isLt
    simp [blocks]
    omega⟩

theorem blocksTrace_at_block (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (i : Fin ((block tests).length + 1)) :
    (blocksTrace (before ++ tests :: after)).layer (blockLayer before tests after i) =
      (blockTrace tests).layer i := by
  induction before with
  | nil => simpa [blocksTrace, blockLayer, blocks] using
      layer_append_left (blockTrace tests) (blocksTrace after) i
  | cons head rest ih =>
    let inner := blockLayer rest tests after i
    have atInner : blockLayer (head :: rest) tests after i =
        ⟨(block head).length + inner.val, append_right_bound inner⟩ := by
      apply Fin.ext
      simp [blockLayer, inner, blocks, Nat.add_assoc]
    rw [atInner]
    exact (layer_append_right (blockTrace head) (blocksTrace (rest ++ tests :: after)) inner).trans ih

def scheduleCut (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (i : Fin ((schedule before tests after).length + 1)) : LayeredWord 2 → Bool :=
  cut (before ++ tests :: after)
    (Fin.cast (congrArg (fun acts : List Update => acts.length + 1) (schedule_eq before tests after)) i)

private theorem transportCut_valid {acts acts' : List Update} (eq : acts = acts')
    {c : Fin (acts'.length + 1) → LayeredWord 2 → Bool}
    (valid : LayeredGraphCut (graph acts') c) : LayeredGraphCut (graph acts)
      (fun i => c (Fin.cast (congrArg (fun xs : List Update => xs.length + 1) eq) i)) := by
  subst acts
  exact valid

theorem scheduleCut_valid (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    LayeredGraphCut (graph (schedule before tests after)) (scheduleCut before tests after) :=
  transportCut_valid (schedule_eq before tests after) (cut_valid (before ++ tests :: after))

theorem scheduleCut_clearLabel (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (i : Fin (tests.length + 1)) (word : LayeredWord 2) :
    scheduleCut before tests after (clearLayer before tests after i) word =
      activeLabel (tailExists tests i.val) (decode word) := by
  let j : Fin ((scan clearBit tests).length + 1) := ⟨i.val, by simpa [scan] using i.isLt⟩
  let k : Fin ((block tests).length + 1) := ⟨(firstHalf tests).length + j.val, by
    simp [block, secondHalf]⟩
  have same : Fin.cast (congrArg (fun acts : List Update => acts.length + 1)
      (schedule_eq before tests after)) (clearLayer before tests after i) =
      blockLayer before tests after k := by
    apply Fin.ext
    simp [clearLayer, blockLayer, j, k, Nat.add_assoc]
  rw [scheduleCut, same, cut, blocksTrace_at_block]
  exact congrFun (blockTrace_clear tests j) (decode word)

theorem scheduleCut_clear (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (i : Fin (tests.length + 1)) :
    scheduleCut before tests after (clearLayer before tests after i) (encode 1) =
      tailExists tests i.val := by
  rw [scheduleCut_clearLabel, decode_encode, activeLabel_one]

/-- The canonical cut gives the greatest state-one label at each clear-scan layer. -/
theorem clearLayer_le_tail (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) {c : _}
    (valid : LayeredGraphCut (graph (schedule before tests after)) c) (i : Fin (tests.length + 1)) :
    c (clearLayer before tests after i) (encode 1) ≤ tailExists tests i.val := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [clearLayer_finish before tests after valid]
    exact Bool.false_le _
  | cast j ih =>
    have recurrence : tailExists tests j.val = (tests[j.val] || tailExists tests (j.val + 1)) := by
      rw [tailExists, List.drop_eq_getElem_cons j.isLt]
      rfl
    change c (clearLayer before tests after j.castSucc) (encode 1) ≤ tailExists tests j.val
    rw [recurrence]
    cases hit : tests[j.val]
    · simp only [Bool.false_or]
      refine le_trans (Bool.le_iff_imp.mpr (fun previous => ?_)) ih
      cases next : c (clearLayer before tests after j.succ) (encode 1)
      · have witness := clearLayer_drop_witness before tests after valid j previous next
        simp [hit] at witness
      · rfl
    · exact Bool.le_true _

end PEqualNP.ResolutionCover.SliceComparator.OrderedTailCut
