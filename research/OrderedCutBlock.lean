import LayeredCutGraph
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedCutBlock

abbrev State := Fin 4
abbrev Update := State → State

def entry (q : State) : State := if q.val < 2 then 0 else 2

def setBit (q : State) : State := if q.val < 2 then 1 else 3

def expose (q : State) : State := if q = 2 then 1 else q

def clearBit (q : State) : State := if q = 1 then 0 else q

def exit (q : State) : State := if q = 0 then 0 else 2

theorem updates_nondecreasing : Monotone entry ∧ Monotone setBit ∧ Monotone expose ∧
    Monotone clearBit ∧ Monotone exit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b
    fin_cases a <;> fin_cases b <;> decide

def run (acts : List Update) (q : State) : State :=
  acts.foldl (fun state act => act state) q

@[simp] theorem run_nil (q : State) : run [] q = q := rfl

@[simp] theorem run_cons (act : Update) (acts : List Update) (q : State) :
    run (act :: acts) q = run acts (act q) := rfl

@[simp] theorem run_append (left right : List Update) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp [run, List.foldl_append]

def scan (act : Update) (tests : List Bool) : List Update :=
  tests.map fun test => if test then act else id

theorem run_scan (act : Update) (idempotent : ∀ q, act (act q) = act q)
    (tests : List Bool) (q : State) :
    run (scan act tests) q = if tests.any id then act q else q := by
  induction tests generalizing q with
  | nil => rfl
  | cons test tests ih =>
    simp only [scan, List.map_cons, run_cons, List.any_cons, id_eq]
    change run (scan act tests) ((if test then act else id) q) = _
    rw [ih]
    cases test <;> by_cases h : tests.any id = true <;> simp [h, idempotent]

private theorem setBit_idempotent (q : State) : setBit (setBit q) = setBit q := by
  fin_cases q <;> decide

private theorem clearBit_idempotent (q : State) : clearBit (clearBit q) = clearBit q := by
  fin_cases q <;> decide

def firstHalf (tests : List Bool) : List Update :=
  [entry] ++ scan setBit tests ++ [expose]

def secondHalf (tests : List Bool) : List Update :=
  scan clearBit tests ++ [exit]

def block (tests : List Bool) : List Update := firstHalf tests ++ secondHalf tests

private theorem scan_nondecreasing {act : Update} (h : Monotone act) (tests : List Bool)
    {f : Update} (occurs : f ∈ scan act tests) : Monotone f := by
  obtain ⟨test, _, rfl⟩ := List.mem_map.mp occurs
  cases test
  · exact monotone_id
  · exact h

theorem block_nondecreasing (tests : List Bool) {f : Update} (occurs : f ∈ block tests) :
    Monotone f := by
  obtain ⟨hEntry, hSet, hExpose, hClear, hExit⟩ := updates_nondecreasing
  simp [block, firstHalf, secondHalf] at occurs
  rcases occurs with rfl | occurs | rfl | occurs | rfl
  · exact hEntry
  · exact scan_nondecreasing hSet tests occurs
  · exact hExpose
  · exact scan_nondecreasing hClear tests occurs
  · exact hExit

theorem run_firstHalf (tests : List Bool) (q : State) :
    run (firstHalf tests) q = expose (if tests.any id then setBit (entry q) else entry q) := by
  simp [firstHalf, run_scan setBit setBit_idempotent]

theorem run_secondHalf (tests : List Bool) (q : State) :
    run (secondHalf tests) q = exit (if tests.any id then clearBit q else q) := by
  simp [secondHalf, run_scan clearBit clearBit_idempotent]

theorem run_block (tests : List Bool) (q : State) : run (block tests) q = entry q := by
  rw [block, run_append, run_secondHalf, run_firstHalf]
  cases tests.any id <;> fin_cases q <;> decide

def encode (q : State) : LayeredWord 2 := fun i =>
  if i = 0 then decide (q.val % 2 = 1) else decide (2 ≤ q.val)

def decode (x : LayeredWord 2) : State :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0), by
    cases x 0 <;> cases x 1 <;> decide⟩

@[simp] theorem decode_encode (q : State) : decode (encode q) = q := by
  fin_cases q <;> decide

@[simp] theorem encode_decode (x : LayeredWord 2) : encode (decode x) = x := by
  funext i
  fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;>
    norm_num [encode, decode, h₀, h₁]

private theorem encode_high_entry (q : State) : encode (entry q) 1 = encode q 1 := by
  fin_cases q <;> decide

def graph (acts : List Update) : LayeredCutGraph 2 acts.length where
  start x := !(x 1)
  finish x := x 1
  edge i x y := decide (acts[i.val] (decode x) = decode y)

def route (acts : List Update) (q : State) (t : Fin (acts.length + 1)) : LayeredWord 2 :=
  encode (run (acts.take t.val) q)

@[simp] theorem route_zero (acts : List Update) (q : State) :
    route acts q 0 = encode q := by simp [route]

@[simp] theorem route_last (acts : List Update) (q : State) :
    route acts q (Fin.last acts.length) = encode (run acts q) := by simp [route]

private theorem route_next (acts : List Update) (q : State) (i : Fin acts.length) :
    route acts q i.succ = encode (acts[i.val] (decode (route acts q i.castSucc))) := by
  change encode (run (acts.take (i.val + 1)) q) =
    encode (acts[i.val] (decode (encode (run (acts.take i.val) q))))
  rw [List.take_succ_eq_append_getElem i.isLt, run_append, run_cons, run_nil, decode_encode]

theorem route_edge (acts : List Update) (q : State) (i : Fin acts.length) :
    (graph acts).edge i (route acts q i.castSucc) (route acts q i.succ) = true := by
  rw [route_next]
  simp [graph]

theorem deterministic_route (acts : List Update) (path : Fin (acts.length + 1) → LayeredWord 2)
    (edges : ∀ i, (graph acts).edge i (path i.castSucc) (path i.succ) = true)
    (t : Fin (acts.length + 1)) : path t = route acts (decode (path 0)) t := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih =>
    have step : acts[i.val] (decode (path i.castSucc)) = decode (path i.succ) := by
      simpa [graph] using edges i
    rw [route_next, ← ih, step, encode_decode]

def blocks (tests : List (List Bool)) : List Update := tests.flatMap block

theorem run_blocks_high (tests : List (List Bool)) (q : State) :
    encode (run (blocks tests) q) 1 = encode q 1 := by
  induction tests generalizing q with
  | nil => rfl
  | cons test tests ih =>
    change encode (run (block test ++ blocks tests) q) 1 = encode q 1
    rw [run_append, run_block, ih, encode_high_entry]

private theorem run_blocks_fixed (tests : List (List Bool)) {q : State} (hq : entry q = q) :
    run (blocks tests) q = q := by
  induction tests with
  | nil => rfl
  | cons test tests ih =>
    change run (block test ++ blocks tests) q = q
    rwa [run_append, run_block, hq]

theorem blocks_safe (tests : List (List Bool)) : ¬ (graph (blocks tests)).HasFullPath := by
  rintro ⟨path, hp⟩
  have init : !(path 0 1) = true := hp.starts
  have last : path (Fin.last (blocks tests).length) 1 = true := hp.finishes
  rw [deterministic_route _ path hp.edges, route_last, run_blocks_high, encode_decode] at last
  simp [last] at init

def schedule (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    List Update := (blocks before ++ firstHalf tests) ++ (secondHalf tests ++ blocks after)

theorem schedule_eq (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    schedule before tests after = blocks (before ++ tests :: after) := by
  simp [blocks, schedule, block, List.append_assoc]

theorem schedule_steps_nondecreasing (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (i : Fin (schedule before tests after).length) :
    Monotone (schedule before tests after)[i.val] := by
  have occurs : (schedule before tests after)[i.val] ∈ schedule before tests after :=
    List.getElem_mem _
  have inBlocks := (congrArg (fun acts => (schedule before tests after)[i.val] ∈ acts)
    (schedule_eq before tests after)).mp occurs
  obtain ⟨blockTests, _, inBlock⟩ := List.mem_flatMap.mp inBlocks
  exact block_nondecreasing blockTests inBlock

theorem schedule_safe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    ¬ (graph (schedule before tests after)).HasFullPath := by
  rw [schedule_eq]
  exact blocks_safe _

def probe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    Fin ((schedule before tests after).length + 1) :=
  ⟨(blocks before ++ firstHalf tests).length, by simp [schedule]; omega⟩

private theorem route_probe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (q : State) (hq : entry q = q) :
    route (schedule before tests after) q (probe before tests after) =
      encode (expose (if tests.any id then setBit q else q)) := by
  change encode (run (((blocks before ++ firstHalf tests) ++ (secondHalf tests ++ blocks after)).take
    (blocks before ++ firstHalf tests).length) q) = _
  rw [List.take_left, run_append, run_blocks_fixed before hq, run_firstHalf, hq]

private theorem cut_along_route {acts : List Update}
    {c : Fin (acts.length + 1) → LayeredWord 2 → Bool} (valid : LayeredGraphCut (graph acts) c)
    (q : State) : Monotone (fun t => c t (route acts q t)) := by
  apply Fin.monotone_iff_le_succ.mpr
  exact fun i => valid.step i (route_edge acts q i)

/-- All coherent cuts report the OR of the witness bits at the selected block probe. -/
theorem probe_forced (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    {c : Fin ((schedule before tests after).length + 1) → LayeredWord 2 → Bool}
    (valid : LayeredGraphCut (graph (schedule before tests after)) c) :
    c (probe before tests after) (encode 1) = tests.any id := by
  cases h : tests.any id with
  | false =>
    have atProbe : route (schedule before tests after) 2 (probe before tests after) = encode 1 := by
      rw [route_probe before tests after 2 (by decide), h]
      rfl
    have finalRoute : route (schedule before tests after) 2 (Fin.last _) = encode 2 := by
      rw [route_last, schedule_eq, run_blocks_fixed _ (q := 2) (by decide)]
    have finish : (graph (schedule before tests after)).finish
        (route (schedule before tests after) 2 (Fin.last _)) = true := by
      rw [finalRoute]
      exact show encode 2 1 = true by decide
    have no := valid.rejects _ finish
    have le := cut_along_route valid 2 (Fin.le_last (probe before tests after))
    change c (probe before tests after) (route _ 2 _) ≤ c (Fin.last _) (route _ 2 _) at le
    rw [atProbe, no] at le
    exact le_antisymm le (Bool.false_le _)
  | true =>
    have atProbe : route (schedule before tests after) 0 (probe before tests after) = encode 1 := by
      rw [route_probe before tests after 0 (by decide), h]
      rfl
    have start : (graph (schedule before tests after)).start (route (schedule before tests after) 0 0) = true := by
      rw [route_zero]
      exact show !(encode 0 1) = true by decide
    have yes := valid.accepts _ start
    have le := cut_along_route valid 0 (Fin.zero_le (probe before tests after))
    change c 0 (route _ 0 0) ≤ c (probe before tests after) (route _ 0 _) at le
    rw [yes, atProbe] at le
    exact le_antisymm (Bool.le_true _) le

end PEqualNP.ResolutionCover.SliceComparator.OrderedCutBlock
