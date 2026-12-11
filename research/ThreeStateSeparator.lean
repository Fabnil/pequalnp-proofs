import Mathlib

namespace ThreeStateSeparator

abbrev State := Fin 3
abbrev Update := State → State
abbrev Label := ℕ → State → Bool

def raise (q : State) : State := if q = 0 then 1 else q
def kill (q : State) : State := if q = 1 then 2 else q
def reset (q : State) : State := if q = 2 then 2 else 0

theorem updates_ordered : Monotone raise ∧ Monotone kill ∧ Monotone reset := by decide

def run (acts : List Update) (q : State) : State := acts.foldl (fun x f => f x) q

@[simp] theorem run_nil (q : State) : run [] q = q := rfl
@[simp] theorem run_cons (f : Update) (acts : List Update) (q : State) :
    run (f :: acts) q = run acts (f q) := rfl
@[simp] theorem run_append (a b : List Update) (q : State) :
    run (a ++ b) q = run b (run a q) := by simp [run, List.foldl_append]

def scan (f : Update) (tests : List Bool) : List Update :=
  tests.map (fun test => if test then f else id)

theorem run_scan (f : Update) (fixed : ∀ q, f (f q) = f q)
    (tests : List Bool) (q : State) :
    run (scan f tests) q = if tests.any id then f q else q := by
  induction tests generalizing q with
  | nil => rfl
  | cons test tests ih =>
    simp only [scan, List.map_cons, run_cons, List.any_cons, id_eq]
    change run (scan f tests) ((if test then f else id) q) = _
    rw [ih]
    cases test <;> by_cases h : tests.any id = true <;> simp [h, fixed]

theorem run_idle (n : ℕ) (q : State) : run (List.replicate n id) q = q := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

structure Block where
  yesTests : List Bool
  noTests : List Bool
  earlyPad : ℕ
  latePad : ℕ

namespace Block

def pre (b : Block) : List Update := scan raise b.yesTests ++ List.replicate b.earlyPad id
def rest (b : Block) : List Update := scan kill b.noTests ++ List.replicate b.latePad id
def body (b : Block) : List Update := b.pre ++ b.rest
def word (b : Block) : List Update := b.body ++ [reset]

def Disjoint (b : Block) : Prop := b.yesTests.any id = true → b.noTests.any id = false

def Selects (b : Block) (f : Bool) : Prop :=
  (b.yesTests.any id = true → f = true) ∧ (b.noTests.any id = true → f = false)

@[simp] theorem word_length (b : Block) : b.word.length = b.body.length + 1 := by simp [word]

theorem probe_inside (b : Block) : b.pre.length < b.word.length := by
  simp [body]

theorem run_pre (b : Block) (q : State) :
    run b.pre q = if b.yesTests.any id then raise q else q := by
  rw [pre, run_append, run_idle, run_scan raise (by decide)]

theorem run_rest (b : Block) (q : State) :
    run (b.rest ++ [reset]) q = reset (if b.noTests.any id then kill q else q) := by
  rw [rest, run_append, run_append, run_idle, run_scan kill (by decide), run_cons, run_nil]

theorem run_word_zero (b : Block) (safe : b.Disjoint) : run b.word 0 = 0 := by
  rw [word, body, List.append_assoc, run_append, run_pre, run_rest]
  cases yes : b.yesTests.any id
  · cases b.noTests.any id <;> simp [kill, reset]
  · simp [safe yes, raise, reset]

theorem run_word_two (b : Block) : run b.word 2 = 2 := by
  rw [word, body, List.append_assoc, run_append, run_pre, run_rest]
  cases b.yesTests.any id <;> cases b.noTests.any id <;> simp [raise, kill, reset]

theorem run_word_range (b : Block) (q : State) : run b.word q = 0 ∨ run b.word q = 2 := by
  rw [word, run_append, run_cons, run_nil, reset]
  split <;> simp

end Block

def word (bs : List Block) : List Update := bs.flatMap Block.word

@[simp] theorem word_nil : word [] = [] := rfl
@[simp] theorem word_cons (b : Block) (bs : List Block) :
    word (b :: bs) = b.word ++ word bs := rfl
@[simp] theorem word_append (a b : List Block) : word (a ++ b) = word a ++ word b := by
  simp [word]

theorem run_word_zero (bs : List Block) (safe : ∀ b ∈ bs, b.Disjoint) : run (word bs) 0 = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [word_cons, run_append, b.run_word_zero (safe b (by simp))]
    exact ih (fun x hx => safe x (by simp [hx]))

theorem run_word_two (bs : List Block) : run (word bs) 2 = 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [word_cons, run_append, b.run_word_two, ih]

theorem shared_rank_two (bs : List Block) (nonempty : bs ≠ [])
    (safe : ∀ b ∈ bs, b.Disjoint) : Set.range (run (word bs)) = {0, 2} := by
  ext q
  constructor
  · rintro ⟨initial, rfl⟩
    cases bs with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      rw [word_cons, run_append]
      rcases b.run_word_range initial with low | high
      · rw [low, run_word_zero bs (fun x hx => safe x (by simp [hx]))]
        simp
      · rw [high, run_word_two bs]
        simp
  · intro member
    rcases (show q = 0 ∨ q = 2 from by simpa using member) with rfl | rfl
    · exact ⟨0, run_word_zero bs safe⟩
    · exact ⟨2, run_word_two bs⟩

structure Coherent (acts : List Update) (c : Label) : Prop where
  start : c 0 0 = true
  finish : c acts.length 2 = false
  step : ∀ (i : Fin acts.length) q, c i.val q ≤ c (i.val + 1) (acts[i.val] q)

theorem Coherent.segment (before middle after : List Update) {c : Label}
    (cut : Coherent (before ++ middle ++ after) c) (q : State) :
    c before.length q ≤ c (before.length + middle.length) (run middle q) := by
  induction middle generalizing before q with
  | nil => simp
  | cons f middle ih =>
    have inside : before.length < (before ++ f :: middle ++ after).length := by simp
    let i : Fin (before ++ f :: middle ++ after).length := ⟨before.length, inside⟩
    have letter : (before ++ f :: middle ++ after)[i.val] = f := by
      simp [i, List.getElem_append_right]
    have edge := cut.step i q
    rw [letter] at edge
    have tailCut : Coherent ((before ++ [f]) ++ middle ++ after) c := by
      simpa [List.append_assoc] using cut
    have tail := ih (before ++ [f]) tailCut (f q)
    have total := edge.trans (by simpa [i] using tail)
    simpa [i, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using total

def probe (before : List Block) (b : Block) : ℕ := (word before ++ b.pre).length

theorem force_positive (before : List Block) (b : Block) (after : List Block)
    (safeBefore : ∀ a ∈ before, a.Disjoint) {c : Label}
    (cut : Coherent (word (before ++ b :: after)) c) (yes : b.yesTests.any id = true) :
    c (probe before b) 1 = true := by
  let front := word before ++ b.pre
  let tail := (b.rest ++ [reset]) ++ word after
  have current : Coherent ([] ++ front ++ tail) c := by
    simpa [front, tail, Block.word, Block.body, List.append_assoc] using cut
  have h := Coherent.segment [] front tail current 0
  have reaches : run front 0 = 1 := by
    simp [front, run_word_zero before safeBefore, b.run_pre, yes, raise]
  simpa [probe, front, reaches, cut.start, Bool.le_iff_imp] using h

theorem force_negative (before : List Block) (b : Block) (after : List Block)
    {c : Label} (cut : Coherent (word (before ++ b :: after)) c)
    (no : b.noTests.any id = true) : c (probe before b) 1 = false := by
  let front := word before ++ b.pre
  let tail := (b.rest ++ [reset]) ++ word after
  have current : Coherent (front ++ tail ++ []) c := by
    simpa [front, tail, Block.word, Block.body, List.append_assoc] using cut
  have h := Coherent.segment front tail [] current 1
  have goesTo : run tail 1 = 2 := by
    change run ((b.rest ++ [reset]) ++ word after) 1 = 2
    rw [run_append, b.run_rest, no]
    simpa [kill, reset] using run_word_two after
  rw [goesTo] at h
  have finish : c (front.length + tail.length) 2 = false := by
    simpa using current.finish
  rw [finish] at h
  exact le_antisymm h (Bool.false_le _)

def chosen (choice : Bool) (q : State) : Bool := decide (q = 0) || (choice && decide (q = 1))

private theorem chosen_raise : ∀ q, chosen true q ≤ chosen true (raise q) := by decide
private theorem chosen_kill : ∀ q, chosen false q ≤ chosen false (kill q) := by decide

theorem Block.body_holds {b : Block} {f : Bool} (select : b.Selects f)
    {act : Update} (inside : act ∈ b.body) (q : State) : chosen f q ≤ chosen f (act q) := by
  rcases List.mem_append.mp inside with yes | no
  · rcases List.mem_append.mp yes with enabled | idle
    · obtain ⟨test, mem, rfl⟩ := List.mem_map.mp enabled
      cases test
      · exact le_rfl
      · have fit := select.1 (List.any_eq_true.mpr ⟨true, mem, rfl⟩)
        simpa [fit] using chosen_raise q
    · simp [(List.mem_replicate.mp idle).2]
  · rcases List.mem_append.mp no with enabled | idle
    · obtain ⟨test, mem, rfl⟩ := List.mem_map.mp enabled
      cases test
      · exact le_rfl
      · have fit := select.2 (List.any_eq_true.mpr ⟨true, mem, rfl⟩)
        simpa [fit] using chosen_kill q
    · simp [(List.mem_replicate.mp idle).2]

def selectedWord (rows : List (Block × Bool)) : List Update := word (rows.map Prod.fst)

@[simp] theorem selectedWord_nil : selectedWord [] = [] := rfl
@[simp] theorem selectedWord_cons (b : Block × Bool) (bs : List (Block × Bool)) :
    selectedWord (b :: bs) = b.1.word ++ selectedWord bs := rfl

def compiled : List (Block × Bool) → Label
  | [], _, q => chosen false q
  | b :: bs, i, q =>
    if i < b.1.word.length then chosen b.2 q else compiled bs (i - b.1.word.length) q

@[simp] theorem compiled_start (rows : List (Block × Bool)) : compiled rows 0 0 = true := by
  cases rows <;> simp [compiled, chosen]

@[simp] theorem compiled_finish (rows : List (Block × Bool)) :
    compiled rows (selectedWord rows).length 2 = false := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    rw [selectedWord_cons, List.length_append, compiled,
      ite_eq_right (by omega), Nat.add_sub_cancel_left, ih]

theorem compiled_step (rows : List (Block × Bool))
    (good : ∀ b ∈ rows, b.1.Selects b.2) (i : Fin (selectedWord rows).length) (q : State) :
    compiled rows i.val q ≤ compiled rows (i.val + 1) ((selectedWord rows)[i.val] q) := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    have correct := good b (by simp)
    by_cases inBlock : i.val < b.1.word.length
    · have thisAct : (selectedWord (b :: bs))[i.val] = b.1.word[i.val]'inBlock :=
        List.getElem_append_left inBlock
      by_cases notReset : i.val < b.1.body.length
      · have next : i.val + 1 < b.1.word.length := by simp; omega
        have inWord : b.1.word[i.val]'inBlock = b.1.body[i.val]'notReset :=
          List.getElem_append_left notReset
        rw [thisAct, inWord]
        simp only [compiled, ite_eq_left inBlock, ite_eq_left next]
        exact b.1.body_holds correct (List.getElem_mem notReset) q
      · have last : i.val = b.1.body.length := by
          simp only [Block.word_length] at inBlock
          omega
        have next : i.val + 1 = b.1.word.length := by simp [last]
        have resetAt (j : ℕ) (valid : j < (b.1.body ++ [reset]).length)
            (atLast : j = b.1.body.length) : (b.1.body ++ [reset])[j] = reset := by
          subst j
          simp [List.getElem_append_right]
        have isReset : b.1.word[i.val]'inBlock = reset := resetAt _ inBlock last
        rw [thisAct, isReset]
        simp only [compiled, ite_eq_left inBlock, next, lt_irrefl, ite_false, Nat.sub_self]
        by_cases high : q = 2
        · simp [high, chosen]
        · rw [reset, ite_eq_right high, compiled_start]
          exact Bool.le_true _
    · have skip : b.1.word.length ≤ i.val := Nat.le_of_not_lt inBlock
      have skipNext : ¬ i.val + 1 < b.1.word.length := by omega
      have tailBound : i.val - b.1.word.length < (selectedWord bs).length := by
        have bound : i.val < b.1.word.length + (selectedWord bs).length := calc
          i.val < (selectedWord (b :: bs)).length := i.isLt
          _ = _ := by rw [selectedWord_cons, List.length_append]
        omega
      let j : Fin (selectedWord bs).length := ⟨i.val - b.1.word.length, tailBound⟩
      have thisAct : (selectedWord (b :: bs))[i.val] = (selectedWord bs)[j.val] :=
        List.getElem_append_right skip
      have nextTime : i.val + 1 - b.1.word.length = j.val + 1 := by change _ = _ - _ + 1; omega
      rw [thisAct]
      simp only [compiled, ite_eq_right inBlock, ite_eq_right skipNext, nextTime]
      exact ih (fun x hx => good x (by simp [hx])) j

theorem compiled_coherent (rows : List (Block × Bool)) (good : ∀ b ∈ rows, b.1.Selects b.2) :
    Coherent (selectedWord rows) (compiled rows) :=
  ⟨compiled_start rows, compiled_finish rows, compiled_step rows good⟩

theorem compiled_skip (before after : List (Block × Bool)) (t : ℕ) (q : State) :
    compiled (before ++ after) ((selectedWord before).length + t) q = compiled after t q := by
  induction before with
  | nil => simp
  | cons b bs ih =>
    rw [List.cons_append, selectedWord_cons, List.length_append, Nat.add_assoc]
    rw [compiled, ite_eq_right (by omega), Nat.add_sub_cancel_left, ih]

theorem compiled_probe (before : List (Block × Bool)) (b : Block) (f : Bool)
    (after : List (Block × Bool)) :
    compiled (before ++ (b, f) :: after) (probe (before.map Prod.fst) b) 1 = f := by
  rw [probe, List.length_append]
  change compiled (before ++ (b, f) :: after) ((selectedWord before).length + b.pre.length) 1 = f
  rw [compiled_skip, compiled, ite_eq_left b.probe_inside]
  simp [chosen]

theorem cut_gives_separator (before : List Block) (b : Block) (after : List Block)
    (safe : ∀ a ∈ before, a.Disjoint) {c : Label}
    (cut : Coherent (word (before ++ b :: after)) c) : b.Selects (c (probe before b) 1) :=
  ⟨force_positive before b after safe cut, force_negative before b after cut⟩

/-- An ordinary separator is exactly the shared probe function of some coherent cut. -/
theorem clock_iff_separator {α : Type*} (rows : List α) (block : α → Block)
    (safe : ∀ x ∈ rows, (block x).Disjoint) (f : α → Bool) :
    (∃ c, Coherent (word (rows.map block)) c ∧
      ∀ before x after, rows = before ++ x :: after →
        c (probe (before.map block) (block x)) 1 = f x) ↔
    ∀ x ∈ rows, (block x).Selects (f x) := by
  constructor
  · rintro ⟨c, cut, atProbe⟩ x mem
    obtain ⟨before, after, split⟩ := List.append_of_mem mem
    have cut' : Coherent (word (before.map block ++ block x :: after.map block)) c := by
      simpa [split] using cut
    have safeBefore : ∀ a ∈ before.map block, a.Disjoint := by
      rintro _ h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact safe y (by simp [split, hy])
    rw [← atProbe before x after split]
    exact cut_gives_separator (before.map block) (block x) (after.map block) safeBefore cut'
  · intro good
    let picks := rows.map (fun x => (block x, f x))
    have valid : ∀ p ∈ picks, p.1.Selects p.2 := by
      intro p mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact good x hx
    refine ⟨compiled picks, ?_, ?_⟩
    · simpa [picks, selectedWord, List.map_map, Function.comp_def] using compiled_coherent picks valid
    · intro before x after split
      have read := compiled_probe (before.map fun y => (block y, f y))
        (block x) (f x) (after.map fun y => (block y, f y))
      simpa [picks, split, List.map_map, Function.comp_def] using read

end ThreeStateSeparator
