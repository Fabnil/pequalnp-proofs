import OrderedSmallGenerators

namespace PEqualNP.ResolutionCover.OrderedReplayProbe

open OrderedSmallGenerators

def Follows (steps : List Map) (offset : Nat) (cut : Nat → State → Bool) : Prop :=
  ∀ (i : Nat) (within : i < steps.length) (q : State),
    cut (offset + i) q = true → cut (offset + i + 1) ((steps[i]'within) q) = true

def IsCut (steps : List Map) (cut : Nat → State → Bool) : Prop :=
  cut 0 0 = true ∧ cut steps.length 3 = false ∧ Follows steps 0 cut

private theorem follows_left {left right : List Map} {offset : Nat}
    {cut : Nat → State → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows left offset cut := by
  intro i within q yes
  have bound : i < (left ++ right).length := by simp only [List.length_append]; omega
  simpa only [List.getElem_append_left within] using whole i bound q yes

private theorem follows_right {left right : List Map} {offset : Nat}
    {cut : Nat → State → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows right (offset + left.length) cut := by
  intro i within q yes
  have bound : left.length + i < (left ++ right).length := by
    simpa only [List.length_append, Nat.add_lt_add_iff_left] using within
  have atIndex : (left ++ right)[left.length + i]'bound = right[i]'within := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have next := whole (left.length + i) bound q (by simpa only [Nat.add_assoc] using yes)
  simpa only [Nat.add_assoc, atIndex] using next

private theorem run_accepts (steps : List Map) (offset : Nat) (cut : Nat → State → Bool)
    (follows : Follows steps offset cut) (q : State) (yes : cut offset q = true) :
    cut (offset + steps.length) (run steps q) = true := by
  induction steps generalizing offset q with
  | nil => simpa [run] using yes
  | cons update tail ih =>
    have next : cut (offset + 1) (update q) = true := by
      have step := follows 0 (by simp) q (by simpa only [Nat.add_zero] using yes)
      change cut (offset + 0 + 1) (update q) = true at step
      simpa only [Nat.add_zero] using step
    have followsTail : Follows tail (offset + 1) cut := by
      exact follows_right (left := [update]) (right := tail) follows
    simpa [run, Nat.add_assoc, Nat.add_comm 1 tail.length] using
      ih (offset + 1) followsTail (update q) next

/-- A prefix path forces acceptance, and a suffix path to the forbidden state forces rejection. -/
theorem label_of_probe_paths {left right : List Map} {cut : Nat → State → Bool}
    (valid : IsCut (left ++ right) cut) (q : State) (bit : Bool)
    (positive : bit = true → run left 0 = q)
    (negative : bit = false → run right q = 3) : cut left.length q = bit := by
  rcases valid with ⟨starts, rejects, follows⟩
  cases bit with
  | true =>
    have reaches := positive rfl
    have accepted := run_accepts left 0 cut (follows_left follows) 0 starts
    simpa only [Nat.zero_add, reaches] using accepted
  | false =>
    have reaches := negative rfl
    cases label : cut left.length q with
    | false => rfl
    | true =>
      have accepted := run_accepts right left.length cut
        (by simpa only [Nat.zero_add] using follows_right follows) q label
      rw [reaches, ← List.length_append, rejects] at accepted
      cases accepted

/-- A cut label propagates along the path through any complete segment. -/
theorem accepts_through_segment {before segment after : List Map} {cut : Nat → State → Bool}
    (valid : IsCut (before ++ (segment ++ after)) cut) {q : State}
    (accepted : cut before.length q = true) :
    cut (before.length + segment.length) (run segment q) = true := by
  have follows := follows_left (left := segment) (right := after) (follows_right valid.2.2)
  simp only [Nat.zero_add] at follows
  exact run_accepts segment before.length cut follows q accepted

def backwardCut (steps : List Map) (t : Nat) (q : State) : Bool :=
  decide (run (steps.drop t) q ≠ 3)

theorem backwardCut_valid {steps : List Map} (safe : run steps 0 = 0) :
    IsCut steps (backwardCut steps) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [backwardCut, safe]
  · simp [backwardCut, run]
  · intro t within q atState
    simp only [backwardCut, Nat.zero_add] at atState ⊢
    rw [List.drop_eq_getElem_cons within] at atState
    exact atState

def selectLabel (rows : List Row) : Bool :=
  rows.foldl (fun b row => if row.2.any id then b else row.1) false

def forward (rows : List Row) : List Map := rows.flatMap frontRow ++ wordK
def reversePass (rows : List Row) : List Map := rows.reverse.flatMap backRow ++ wordZ
def block (rows : List Row) : List Map := forward rows ++ reversePass rows
def blocks (inputs : List (List Row)) : List Map := inputs.flatMap block

def leftSteps (before : List (List Row)) (rows : List Row) : List Map :=
  blocks before ++ forward rows

def rightSteps (rows : List Row) (after : List (List Row)) : List Map :=
  reversePass rows ++ blocks after

def schedule (before : List (List Row)) (rows : List Row) (after : List (List Row)) :
    List Map := leftSteps before rows ++ rightSteps rows after

private def alphabet : List Map := [f, g, h]

private theorem flat_subset {α : Type} (items : List α) (expand : α → List Map)
    (allowed : ∀ item, expand item ⊆ alphabet) : items.flatMap expand ⊆ alphabet := by
  intro u belongs
  obtain ⟨item, _, inside⟩ := List.mem_flatMap.mp belongs
  exact allowed item inside

private theorem enabled_subset {word : List Map} (allowed : word ⊆ alphabet) (bad : List Bool) :
    enabled word bad ⊆ alphabet := by
  apply flat_subset
  intro flag
  cases flag
  · simp
  · simpa using allowed

theorem schedule_ordered (before : List (List Row)) (rows : List Row) (after : List (List Row))
    (u : Map) (member : u ∈ schedule before rows after) :
    ∀ a b : State, a ≤ b → u a ≤ u b := by
  have macrosAllowed :
      wordC ⊆ alphabet ∧ wordK ⊆ alphabet ∧ wordA ⊆ alphabet ∧ wordD ⊆ alphabet ∧
      wordE₁ ⊆ alphabet ∧ wordE₀ ⊆ alphabet ∧ wordZ ⊆ alphabet := by
    simp only [wordC, wordK, wordA, wordD, wordE₁, wordE₀, wordZ, alphabet, List.subset_def,
      List.mem_cons, List.not_mem_nil, or_false]
    grind
  obtain ⟨c, k, a, d, e₁, e₀, z⟩ := macrosAllowed
  have rowAllowed (row : Row) : frontRow row ⊆ alphabet ∧ backRow row ⊆ alphabet := by
    cases tagged : row.1 <;>
      simp [frontRow, backRow, tagged, c, k, a, d, e₁, e₀, enabled_subset c row.2,
        enabled_subset k row.2, enabled_subset d row.2]
  have fw (rs : List Row) : forward rs ⊆ alphabet :=
    List.append_subset.mpr ⟨flat_subset rs frontRow (fun row => (rowAllowed row).1), k⟩
  have bw (rs : List Row) : reversePass rs ⊆ alphabet :=
    List.append_subset.mpr ⟨flat_subset rs.reverse backRow (fun row => (rowAllowed row).2), z⟩
  have allBlocks (rs : List (List Row)) : blocks rs ⊆ alphabet :=
    flat_subset rs block (fun row => List.append_subset.mpr ⟨fw row, bw row⟩)
  have letters : schedule before rows after ⊆ alphabet :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨allBlocks before, fw rows⟩,
      List.append_subset.mpr ⟨bw rows, allBlocks after⟩⟩
  have inAlphabet := letters member
  simp only [alphabet, List.mem_cons, List.not_mem_nil, or_false] at inAlphabet
  rcases inAlphabet with rfl | rfl | rfl
  · exact generators_order.1
  · exact generators_order.2.1
  · exact generators_order.2.2

private theorem selectLabel_spec (rows : List Row) :
    selectLabel rows = (lastQualifying rows).getD false := by
  have aux (initial : Bool) :
      rows.foldl (fun b row => if row.2.any id then b else row.1) initial =
        (lastQualifying rows).getD initial := by
    induction rows generalizing initial with
    | nil => rfl
    | cons head tail ih =>
      rw [List.foldl_cons, ih, lastQualifying]
      cases lastQualifying tail <;> cases head.2.any id <;> rfl
  exact aux false

private theorem flat_front (rows : List Row) : rows.flatMap frontRow = front rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih => simp [front, ih]

private theorem flat_back (rows : List Row) : rows.reverse.flatMap backRow = back rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih => simp [back, List.reverse_cons, List.flatMap_append, ih]

private theorem block_ends (rows : List Row) :
    run (block rows) 0 = 0 ∧ run (block rows) 3 = 3 := by
  simpa only [block, forward, reversePass, flat_front, flat_back] using whole_block_safe rows

private theorem blocks_ends (inputs : List (List Row)) :
    run (blocks inputs) 0 = 0 ∧ run (blocks inputs) 3 = 3 := by
  induction inputs with
  | nil => exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    change run (block head ++ blocks tail) 0 = 0 ∧ run (block head ++ blocks tail) 3 = 3
    rw [run_append, run_append, (block_ends head).1, (block_ends head).2]
    exact ih

private theorem schedule_ends (before : List (List Row)) (rows : List Row)
    (after : List (List Row)) :
    run (schedule before rows after) 0 = 0 ∧ run (schedule before rows after) 3 = 3 := by
  have join : schedule before rows after = blocks before ++ (block rows ++ blocks after) := by
    simp [schedule, leftSteps, rightSteps, block, List.append_assoc]
  rw [join]
  constructor
  · rw [run_append, (blocks_ends before).1, run_append, (block_ends rows).1, (blocks_ends after).1]
  · rw [run_append, (blocks_ends before).2, run_append, (block_ends rows).2, (blocks_ends after).2]

/-- The chosen address is forced even with arbitrary preceding and following blocks. -/
theorem schedule_forced (before : List (List Row)) (rows : List Row) (after : List (List Row))
    (cut : Nat → State → Bool) (valid : IsCut (schedule before rows after) cut) :
    cut (leftSteps before rows).length 1 = selectLabel rows := by
  refine label_of_probe_paths (right := rightSteps rows after) valid 1 (selectLabel rows) ?_ ?_
  · intro answer
    rw [leftSteps, run_append, (blocks_ends before).1, forward, flat_front, front_forced_bit,
      ← selectLabel_spec, answer]
    rfl
  · intro answer
    rw [rightSteps, run_append, reversePass, flat_back, back_forced_bit, ← selectLabel_spec, answer]
    exact (blocks_ends after).2

/-- Self-contained statement for a Desk card. A row consists of a label and its
counterexample flags. Only the last row whose flags are all false is selected. -/
theorem four_state_replay_safe_forced
    (before after : List (List (Bool × List Bool))) (rows : List (Bool × List Bool)) :
    let f : Fin 4 → Fin 4 := fun q => if q ≤ 1 then 0 else q
    let g : Fin 4 → Fin 4 := fun q => if q = 2 then 1 else q
    let h : Fin 4 → Fin 4 := fun q => if q ≤ 1 then q + 1 else 3
    let enabled := fun (word : List (Fin 4 → Fin 4)) (bad : List Bool) =>
      bad.flatMap fun present => if present then word else []
    let frontRow := fun (row : Bool × List Bool) =>
      if row.1 then [f, g, h] ++ enabled [f] row.2 ++ [g, h, f]
      else [g] ++ enabled [g, h, f] row.2 ++ [f]
    let backRow := fun (row : Bool × List Bool) =>
      if row.1 then enabled [g, h, f] row.2 ++ [f, g]
      else [g, h, f] ++ enabled [g] row.2 ++ [h, f, g]
    let front := fun (rs : List (Bool × List Bool)) => rs.flatMap frontRow ++ [g]
    let back := fun (rs : List (Bool × List Bool)) =>
      rs.reverse.flatMap backRow ++ [h, f, h, f]
    let block := fun rs => front rs ++ back rs
    let left := before.flatMap block ++ front rows
    let steps := left ++ (back rows ++ after.flatMap block)
    let run := fun (q : Fin 4) => steps.foldl (fun s update => update s) q
    let label := rows.foldl (fun b row => if row.2.any id then b else row.1) false
    let coherent := fun (c : Nat → Fin 4 → Bool) =>
      c 0 0 = true ∧ c steps.length 3 = false ∧
        ∀ (i : Nat) (within : i < steps.length) (q : Fin 4),
          c i q = true → c (i + 1) ((steps[i]'within) q) = true
    (∀ u ∈ steps, ∀ a b : Fin 4, a ≤ b → u a ≤ u b) ∧
      run 0 = 0 ∧ run 3 = 3 ∧ (∃ c, coherent c) ∧
      ∀ c, coherent c → c left.length 1 = label := by
  have ends := schedule_ends before rows after
  have existsCut : ∃ c, IsCut (schedule before rows after) c :=
    ⟨_, backwardCut_valid ends.1⟩
  have forced := schedule_forced before rows after
  refine ⟨schedule_ordered before rows after, ends.1, ends.2, ?_, ?_⟩
  · obtain ⟨cut, valid⟩ := existsCut
    refine ⟨cut, valid.1, valid.2.1, ?_⟩
    intro i within q yes
    have atState : cut (0 + i) q = true := by simpa only [Nat.zero_add] using yes
    have next := valid.2.2 i within q atState
    rw [Nat.zero_add] at next
    exact next
  · intro c valid
    refine forced c ⟨valid.1, valid.2.1, ?_⟩
    intro i within q yes
    rw [Nat.zero_add] at yes ⊢
    exact valid.2.2 i within q yes

end PEqualNP.ResolutionCover.OrderedReplayProbe
