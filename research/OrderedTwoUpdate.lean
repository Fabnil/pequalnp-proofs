import OrderedCutBlock

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedTwoUpdate

open OrderedCutBlock
  (State Update run run_nil run_cons run_append run_scan entry encode decode encode_decode
    graph route route_zero route_last route_edge deterministic_route)

def lower (q : State) : State := if q = 3 then 2 else 0

def lift (q : State) : State := if q = 0 then 1 else if q = 1 then 2 else 3

theorem generators_nondecreasing : Monotone lower ∧ Monotone lift := by
  constructor <;> intro a b <;> fin_cases a <;> fin_cases b <;> decide

def firstWord : List Update := [lift, lower, lift, id]

def secondWord : List Update := [lower, lift, lift, id]

def thirdWord : List Update := [lower, lift, id, id]

def fourthWord : List Update := [lift, lower, id, id]

/-- Use the programmed word at a witness and an equally long idle at other slots. -/
def scanWord (word : List Update) (tests : List Bool) : List Update :=
  tests.flatMap fun test => if test then word else List.replicate word.length id

theorem run_idle (count : ℕ) (q : State) : run (List.replicate count id) q = q := by
  induction count with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, run_cons, id_eq] using ih

private theorem run_scanWord_eq_scan (word : List Update) (tests : List Bool) (q : State) :
    run (scanWord word tests) q = run (OrderedCutBlock.scan (run word) tests) q := by
  induction tests generalizing q with
  | nil => rfl
  | cons test rest ih =>
    cases test <;> simp [scanWord, OrderedCutBlock.scan, run_idle] at ih ⊢ <;> apply ih

theorem run_scanWord (word : List Update)
    (stable : ∀ q, run word (run word q) = run word q)
    (tests : List Bool) (q : State) :
    run (scanWord word tests) q = if tests.any id then run word q else q := by
  rw [run_scanWord_eq_scan, run_scan _ stable]

private theorem first_stable (q : State) : run firstWord (run firstWord q) = run firstWord q := by
  fin_cases q <;> decide

private theorem second_stable (q : State) : run secondWord (run secondWord q) = run secondWord q := by
  fin_cases q <;> decide

private theorem third_stable (q : State) : run thirdWord (run thirdWord q) = run thirdWord q := by
  fin_cases q <;> decide

private theorem fourth_stable (q : State) : run fourthWord (run fourthWord q) = run fourthWord q := by
  fin_cases q <;> decide

def firstHalf (tests : List Bool) : List Update :=
  scanWord firstWord tests ++ scanWord secondWord tests

def secondHalf (tests : List Bool) : List Update :=
  scanWord thirdWord tests ++ scanWord fourthWord tests

def block (tests : List Bool) : List Update := firstHalf tests ++ secondHalf tests

theorem run_firstHalf (tests : List Bool) (q : State) :
    run (firstHalf tests) q =
      if tests.any id then run secondWord (run firstWord q) else q := by
  rw [firstHalf, run_append, run_scanWord _ second_stable, run_scanWord _ first_stable]
  cases tests.any id <;> rfl

theorem run_secondHalf (tests : List Bool) (q : State) :
    run (secondHalf tests) q =
      if tests.any id then run fourthWord (run thirdWord q) else q := by
  rw [secondHalf, run_append, run_scanWord _ fourth_stable, run_scanWord _ third_stable]
  cases tests.any id <;> rfl

theorem run_block (tests : List Bool) (q : State) :
    run (block tests) q = if tests.any id then entry q else q := by
  rw [block, run_append, run_secondHalf, run_firstHalf]
  cases tests.any id <;> fin_cases q <;> decide

def blocks (tests : List (List Bool)) : List Update := tests.flatMap block

theorem run_blocks_fixed (tests : List (List Bool)) {q : State} (hq : entry q = q) :
    run (blocks tests) q = q := by
  induction tests with
  | nil => rfl
  | cons test tests ih =>
    change run (block test ++ blocks tests) q = q
    rw [run_append, run_block, hq]
    simpa using ih

theorem run_blocks_high (tests : List (List Bool)) (q : State) :
    encode (run (blocks tests) q) 1 = encode q 1 := by
  induction tests generalizing q with
  | nil => rfl
  | cons test tests ih =>
    change encode (run (block test ++ blocks tests) q) 1 = encode q 1
    rw [run_append, run_block, ih]
    cases test.any id <;> fin_cases q <;> decide

def isGenerator (f : Update) : Prop := f = id ∨ f = lower ∨ f = lift

private theorem scanWord_generators {word : List Update}
    (good : ∀ f ∈ word, isGenerator f) {tests : List Bool} {f : Update}
    (hf : f ∈ scanWord word tests) : isGenerator f := by
  obtain ⟨test, _, fromWord⟩ := List.mem_flatMap.mp hf
  cases test
  · have equal : f = id := List.eq_of_mem_replicate fromWord
    exact Or.inl equal
  · exact good f fromWord

private theorem block_generators (tests : List Bool) {f : Update}
    (present : f ∈ block tests) : isGenerator f := by
  simp only [block, firstHalf, secondHalf, List.mem_append] at present
  rcases present with (h | h) | (h | h)
  all_goals
    apply scanWord_generators _ h
    intro letter member
    simp [firstWord, secondWord, thirdWord, fourthWord, isGenerator] at member ⊢
    aesop

theorem blocks_safe (tests : List (List Bool)) : ¬ (graph (blocks tests)).HasFullPath := by
  rintro ⟨path, hp⟩
  have start : !(path 0 1) = true := hp.starts
  have finish : path (Fin.last (blocks tests).length) 1 = true := hp.finishes
  rw [deterministic_route _ path hp.edges, route_last, run_blocks_high, encode_decode] at finish
  simp [finish] at start

def schedule (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    List Update := (blocks before ++ firstHalf tests) ++ (secondHalf tests ++ blocks after)

theorem schedule_eq (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    schedule before tests after = blocks (before ++ tests :: after) := by
  simp [blocks, schedule, block, List.append_assoc]

theorem schedule_safe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    ¬ (graph (schedule before tests after)).HasFullPath := by
  rw [schedule_eq]
  exact blocks_safe _

theorem schedule_step_two_updates (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (i : Fin (schedule before tests after).length) :
    isGenerator (schedule before tests after)[i.val] := by
  have present : (schedule before tests after)[i.val] ∈ schedule before tests after :=
    List.getElem_mem _
  have inBlocks := (congrArg (fun steps => (schedule before tests after)[i.val] ∈ steps)
    (schedule_eq before tests after)).mp present
  obtain ⟨check, _, inBlock⟩ := List.mem_flatMap.mp inBlocks
  exact block_generators check inBlock

def probe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    Fin ((schedule before tests after).length + 1) :=
  ⟨(blocks before ++ firstHalf tests).length, by simp [schedule]; omega⟩

def blockExit (before : List (List Bool)) (tests : List Bool) (after : List (List Bool)) :
    Fin ((schedule before tests after).length + 1) :=
  ⟨(blocks before ++ block tests).length, by simp [schedule, block]; omega⟩

private theorem route_probe (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    (q : State) (hq : entry q = q) :
    route (schedule before tests after) q (probe before tests after) =
      encode (if tests.any id then run secondWord (run firstWord q) else q) := by
  change encode (run (((blocks before ++ firstHalf tests) ++ (secondHalf tests ++ blocks after)).take
    (blocks before ++ firstHalf tests).length) q) = _
  rw [List.take_left, run_append, run_blocks_fixed _ hq, run_firstHalf]

private theorem route_exit_two (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) :
    route (schedule before tests after) 2 (blockExit before tests after) = encode 2 := by
  have shape : schedule before tests after = (blocks before ++ block tests) ++ blocks after := by
    simp [schedule, block, List.append_assoc]
  change encode (run ((schedule before tests after).take (blocks before ++ block tests).length) 2) = _
  rw [shape, List.take_left, run_append, run_blocks_fixed _ (by decide), run_block]
  cases tests.any id <;> decide

private theorem cut_along_route {steps : List Update}
    {c : Fin (steps.length + 1) → LayeredWord 2 → Bool} (valid : LayeredGraphCut (graph steps) c)
    (q : State) : Monotone (fun t => c t (route steps q t)) := by
  apply Fin.monotone_iff_le_succ.mpr
  exact fun i => valid.step i (route_edge steps q i)

private theorem forbid_on_route (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool))
    {c : Fin ((schedule before tests after).length + 1) → LayeredWord 2 → Bool}
    (valid : LayeredGraphCut (graph (schedule before tests after)) c)
    (t : Fin ((schedule before tests after).length + 1)) :
    c t (route (schedule before tests after) 2 t) = false := by
  have endpoint : route (schedule before tests after) 2 (Fin.last _) = encode 2 := by
    rw [route_last, schedule_eq, run_blocks_fixed _ (q := 2) (by decide)]
  have finish : (graph (schedule before tests after)).finish
      (route (schedule before tests after) 2 (Fin.last _)) = true := by
    rw [endpoint]
    exact show encode 2 1 = true by decide
  have no := valid.rejects _ finish
  have le := cut_along_route valid 2 (Fin.le_last t)
  change c t (route _ 2 t) ≤ c (Fin.last _) (route _ 2 _) at le
  rw [no] at le
  exact le_antisymm le (Bool.false_le _)

/-- The selected checkpoint of any coherent cut reports witness existence. -/
theorem probe_forced (before : List (List Bool)) (tests : List Bool) (after : List (List Bool))
    {c : Fin ((schedule before tests after).length + 1) → LayeredWord 2 → Bool}
    (valid : LayeredGraphCut (graph (schedule before tests after)) c) :
    c (probe before tests after) (encode 2) = tests.any id := by
  cases h : tests.any id with
  | false =>
    have eq := forbid_on_route before tests after valid (probe before tests after)
    rw [route_probe before tests after 2 (by decide), h] at eq
    exact eq
  | true =>
    have atProbe : route (schedule before tests after) 0 (probe before tests after) = encode 2 := by
      rw [route_probe before tests after 0 (by decide), h]
      decide
    have start : (graph (schedule before tests after)).start (route (schedule before tests after) 0 0)
        = true := by
      rw [route_zero]
      exact show !(encode 0 1) = true by decide
    have yes := valid.accepts _ start
    have le := cut_along_route valid 0 (Fin.zero_le (probe before tests after))
    change c 0 (route _ 0 0) ≤ c (probe before tests after) (route _ 0 _) at le
    rw [yes, atProbe] at le
    exact le_antisymm (Bool.le_true _) le

/-- The same state has a rejected label at the block exit. -/
theorem blockExit_forbidden (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool))
    {c : Fin ((schedule before tests after).length + 1) → LayeredWord 2 → Bool}
    (valid : LayeredGraphCut (graph (schedule before tests after)) c) :
    c (blockExit before tests after) (encode 2) = false := by
  have eq := forbid_on_route before tests after valid (blockExit before tests after)
  rw [route_exit_two] at eq
  exact eq

end PEqualNP.ResolutionCover.SliceComparator.OrderedTwoUpdate
