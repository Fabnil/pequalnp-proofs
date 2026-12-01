import OrderedCutBlock
import CutWitnessSearch

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedWitnessCut

open OrderedCutBlock

private theorem rejects_from_suffix {acts : List Update}
    {c : Fin (acts.length + 1) → LayeredWord 2 → Bool}
    (cut : LayeredGraphCut (graph acts) c) (j : Fin (acts.length + 1)) (q : State)
    (forbidden : encode (run (acts.drop j.val) q) 1 = true) :
    c j (encode q) = false := by
  let tail := acts.drop j.val
  have sum : j.val + tail.length = acts.length := by
    have bound := j.isLt
    simp [tail]
    omega
  let lift (k : Fin (tail.length + 1)) : Fin (acts.length + 1) :=
    ⟨j.val + k.val, by have bound := k.isLt; omega⟩
  have liftStart : lift 0 = j := Fin.ext (by simp [lift])
  have liftEnd : lift (Fin.last tail.length) = Fin.last acts.length := Fin.ext sum
  have along : Monotone fun k => c (lift k) (route tail q k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    let i : Fin acts.length := ⟨j.val + k.val, by have bound := k.isLt; omega⟩
    have inTail : tail[k.val] = acts[i.val] := by simp [tail, i, List.getElem_drop]
    have edge := route_edge tail q k
    have same : (graph acts).edge i (route tail q k.castSucc) (route tail q k.succ) = true := by
      simpa only [graph, inTail] using edge
    exact cut.step i same
  have marked : (graph acts).finish (route tail q (Fin.last tail.length)) = true := by
    rw [route_last]
    exact forbidden
  have no := cut.rejects _ marked
  have le := along (Fin.zero_le (Fin.last tail.length))
  change c (lift 0) (route tail q 0) ≤
    c (lift (Fin.last tail.length)) (route tail q (Fin.last tail.length)) at le
  rw [liftStart, route_zero, liftEnd, no] at le
  exact le_antisymm le (Bool.false_le _)

def clearLayer (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (i : Fin (tests.length + 1)) : Fin ((schedule before tests after).length + 1) :=
  ⟨(blocks before ++ firstHalf tests).length + i.val, by
    have bound := i.isLt
    simp [schedule, secondHalf, scan]
    omega⟩

theorem clearLayer_start (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) {c : _}
    (cut : LayeredGraphCut (graph (schedule before tests after)) c) :
    c (clearLayer before tests after 0) (encode 1) = tests.any id := by
  have same : clearLayer before tests after 0 = probe before tests after := Fin.ext (by
    simp [clearLayer, probe])
  rw [same]
  exact probe_forced before tests after cut

theorem clearLayer_finish (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) {c : _}
    (cut : LayeredGraphCut (graph (schedule before tests after)) c) :
    c (clearLayer before tests after (Fin.last tests.length)) (encode 1) = false := by
  apply rejects_from_suffix cut
  have remaining :
      (schedule before tests after).drop
        (clearLayer before tests after (Fin.last tests.length)).val =
          exit :: blocks after := by
    change ((blocks before ++ firstHalf tests) ++
        ((scan clearBit tests ++ [exit]) ++ blocks after)).drop
      ((blocks before ++ firstHalf tests).length + tests.length) = _
    rw [← List.drop_drop, List.drop_left, List.append_assoc]
    exact List.drop_left' (by simp [scan])
  rw [remaining, run_cons]
  change encode (run (blocks after) 2) 1 = true
  rw [run_blocks_high]
  decide

theorem clearLayer_drop_witness (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) {c : _}
    (cut : LayeredGraphCut (graph (schedule before tests after)) c) (i : Fin tests.length)
    (previous : c (clearLayer before tests after i.castSucc) (encode 1) = true)
    (next : c (clearLayer before tests after i.succ) (encode 1) = false) :
    tests[i.val] = true := by
  let j : Fin (schedule before tests after).length :=
    ⟨(blocks before ++ firstHalf tests).length + i.val, by
      have bound := i.isLt
      simp [schedule, secondHalf, scan]
      omega⟩
  have atTest : (schedule before tests after)[j.val] =
      if tests[i.val] then clearBit else id := by
    let front := blocks before ++ firstHalf tests
    let rest := [exit] ++ blocks after
    have inner : i.val < (scan clearBit tests).length := by simp [scan]
    have outer : i.val < (scan clearBit tests ++ rest).length := by
      simp only [List.length_append]; omega
    have head : front.length ≤ front.length + i.val := Nat.le_add_right _ _
    have full : front.length + i.val < (front ++ (scan clearBit tests ++ rest)).length := by
      simp only [List.length_append] at outer ⊢
      omega
    have actual : (front ++ (scan clearBit tests ++ rest))[front.length + i.val]'full =
        (scan clearBit tests)[i.val]'inner := by
      simp only [List.getElem_append_right head, Nat.add_sub_cancel_left,
        List.getElem_append_left inner]
    simpa only [front, rest, ← List.append_assoc, scan, List.getElem_map,
      schedule, secondHalf, j] using actual
  have first : j.castSucc = clearLayer before tests after i.castSucc := Fin.ext rfl
  have second : j.succ = clearLayer before tests after i.succ := Fin.ext (by simp [j, clearLayer, Nat.add_assoc])
  cases value : tests[i.val]
  · have edge : (graph (schedule before tests after)).edge j (encode 1) (encode 1) = true := by
      simp [graph, atTest, value]
    have le := cut.step j edge
    rw [first, second, previous, next] at le
    exact (show ¬ (true : Bool) ≤ false by decide).elim le
  · rfl

/-- A unique witness forces the entire column at state 1 in the second scan. -/
theorem clearLayer_cutoff_unique (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) {c : _}
    (cut : LayeredGraphCut (graph (schedule before tests after)) c) (witness : Fin tests.length)
    (yes : tests[witness.val] = true)
    (unique : ∀ i : Fin tests.length, tests[i.val] = true → i = witness)
    (t : Fin (tests.length + 1)) :
    c (clearLayer before tests after t) (encode 1) = decide (t.val ≤ witness.val) := by
  let label (i : ℕ) := if h : i < tests.length + 1 then
    c (clearLayer before tests after ⟨i, h⟩) (encode 1) else false
  have atStart : label 0 = true := by
    have someWitness : tests.any id = true :=
      List.any_eq_true.mpr ⟨true, yes ▸ List.getElem_mem _, rfl⟩
    simpa [label] using (clearLayer_start _ _ _ cut).trans someWitness
  have atEnd : label tests.length = false := by
    simpa [label, Fin.last] using clearLayer_finish _ _ _ cut
  have onlyDrop (i : ℕ) (inScan : i < tests.length) (previous : label i = true)
      (next : label (i + 1) = false) : i = witness.val := by
    let j : Fin tests.length := ⟨i, inScan⟩
    have atLeft : i < tests.length + 1 := by omega
    have atRight : i + 1 < tests.length + 1 := by omega
    have hit := clearLayer_drop_witness _ _ _ cut j
      (by simpa only [label, dite_eq_left atLeft, j, Fin.castSucc_mk] using previous)
      (by simpa only [label, dite_eq_left atRight, j, Fin.succ_mk] using next)
    exact congrArg Fin.val (unique j hit)
  have inScan : t.val ≤ tests.length := by have bound := t.isLt; omega
  simpa only [label, dite_eq_left t.isLt] using
    CutWitnessSearch.unique_drop_threshold label tests.length witness.val
      atStart atEnd onlyDrop inScan

open CutWitnessSearch (Word search value value_lt)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private theorem value_valid {p : ℕ} {tests : List Bool} (length : tests.length = 2 ^ p)
    (w : Word p) : value w < tests.length := length ▸ value_lt w

def passes {p : ℕ} (tests : List Bool) (length : tests.length = 2 ^ p) (w : Word p) : Bool :=
  tests[value w]'(value_valid length w)

/-- On a populated block the binary search circuit returns a passing witness. -/
theorem search_accepts_ordered_witness {n p : ℕ} {κ : Type} (query : (κ → Bool) → Bool)
    (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p) (x : Word n)
    (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (length : tests.length = 2 ^ p) {c : _}
    (cut : LayeredGraphCut (graph (schedule before tests after)) c)
    (address : ∀ w : Word p, query (Sum.elim (Sum.elim x id) w ∘ wiring) =
      c (clearLayer before tests after ⟨value w, Nat.lt_succ_of_lt (value_valid length w)⟩) (encode 1))
    (hasWitness : tests.any id = true) :
    passes tests length (search query wiring x) = true := by
  let label (i : ℕ) := if h : i < tests.length + 1 then
    c (clearLayer before tests after ⟨i, h⟩) (encode 1) else false
  refine CutWitnessSearch.search_accepts query wiring x label
    ?_ ?_ ?_ (fun _ => passes tests length) ?_
  · intro w
    simpa only [label, dite_eq_left (Nat.lt_succ_of_lt (value_valid length w))] using address w
  · simpa [label] using (clearLayer_start _ _ _ cut).trans hasWitness
  · have final : 2 ^ p < tests.length + 1 := by omega
    simpa [label, final, ← length, Fin.last] using clearLayer_finish _ _ _ cut
  · intro w left right
    let j : Fin tests.length := ⟨value w, value_valid length w⟩
    have one : value w < tests.length + 1 := Nat.lt_succ_of_lt (value_valid length w)
    have two : value w + 1 < tests.length + 1 := Nat.succ_lt_succ (value_valid length w)
    exact clearLayer_drop_witness _ _ _ cut j
      (by simpa only [label, dite_eq_left one, j, Fin.castSucc_mk] using left)
      (by simpa only [label, dite_eq_left two, j, Fin.succ_mk] using right)

/-- With the common input wiring, the witness search costs only p copies of the cut. -/
theorem cmp_witness_of_ordered_cuts {n p g : ℕ} {κ : Type} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p)
    (before after : Word n → List (List Bool)) (tests : Word n → List Bool)
    (length : ∀ x, (tests x).length = 2 ^ p)
    {c : ∀ x : Word n, Fin ((schedule (before x) (tests x) (after x)).length + 1) →
      LayeredWord 2 → Bool}
    (cut : ∀ x, LayeredGraphCut (graph (schedule (before x) (tests x) (after x))) (c x))
    (address : ∀ x (w : Word p), query (Sum.elim (Sum.elim x id) w ∘ wiring) =
      c x (clearLayer (before x) (tests x) (after x)
        ⟨value w, Nat.lt_succ_of_lt (value_valid (length x) w)⟩) (encode 1)) :
    ∃ select : Word n → Word p, Cmp (Fin n) (Fin p) (p * g + 2) select ∧
      ∀ x, (tests x).any id = true → passes (tests x) (length x) (select x) = true :=
  ⟨search query wiring, CutWitnessSearch.cmp_search compiled wiring, fun x =>
    search_accepts_ordered_witness query wiring x _ _ _ (length x) (cut x) (address x)⟩

end PEqualNP.ResolutionCover.SliceComparator.OrderedWitnessCut
