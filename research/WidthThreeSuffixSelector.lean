import Mathlib

namespace WidthThreeSuffixSelector

abbrev State := Fin 3

inductive Letter
  | c0 | c1 | c2 | a001 | a002 | a011 | a022 | ident | a112 | a122
  deriving DecidableEq

instance : Fintype Letter where
  elems := {.c0, .c1, .c2, .a001, .a002, .a011, .a022, .ident, .a112, .a122}
  complete := by intro a; cases a <;> simp

def Letter.eval : Letter → State → State
  | .c0 => ![0, 0, 0]
  | .c1 => ![1, 1, 1]
  | .c2 => ![2, 2, 2]
  | .a001 => ![0, 0, 1]
  | .a002 => ![0, 0, 2]
  | .a011 => ![0, 1, 1]
  | .a022 => ![0, 2, 2]
  | .ident => id
  | .a112 => ![1, 1, 2]
  | .a122 => ![1, 2, 2]

@[simp] theorem eval_ident (x : State) : Letter.ident.eval x = x := rfl

theorem eval_mono (f : Letter) : Monotone f.eval := by
  have tables : ∀ (a : Letter) (x y : State), x ≤ y → a.eval x ≤ a.eval y := by decide
  exact fun _ _ h => tables f _ _ h

theorem eval_surj (f : State → State) (h : Monotone f) : ∃ a : Letter, a.eval = f := by
  have tableCases : ∀ x y z : State, x ≤ y → y ≤ z →
      ∃ a : Letter, a.eval 0 = x ∧ a.eval 1 = y ∧ a.eval 2 = z := by decide
  obtain ⟨a, ha, hb, hc⟩ := tableCases (f 0) (f 1) (f 2)
    (h (show (0 : State) ≤ 1 by decide)) (h (show (1 : State) ≤ 2 by decide))
  refine ⟨a, funext fun q => ?_⟩
  fin_cases q <;> assumption

def run (steps : List Letter) (x : State) : State :=
  steps.foldl (fun x f => f.eval x) x

@[simp] theorem run_nil (x : State) : run [] x = x := rfl

@[simp] theorem run_cons (a : Letter) (tail : List Letter) (x : State) :
    run (a :: tail) x = run tail (a.eval x) := rfl

theorem run_append (a b : List Letter) (x : State) :
    run (a ++ b) x = run b (run a x) := by simp [run, List.foldl_append]

theorem run_mono (w : List Letter) : Monotone (run w) := by
  induction w with
  | nil => exact monotone_id
  | cons a w ih => exact ih.comp (eval_mono a)

def OneImage (w : List Letter) : Prop := ∀ x, run w x = run w 0

theorem oneImage_iff_endpoints (w : List Letter) : OneImage w ↔ run w 0 = run w 2 := by
  constructor
  · intro h
    exact (h 2).symm
  · intro h x
    apply le_antisymm
    · rw [h]
      exact run_mono w (Fin.le_last x)
    · exact run_mono w (Fin.zero_le x)

def Letter.collapses (a : Letter) : Bool := a.eval 0 == a.eval 2

def badPair (a b : Letter) : Bool := b.eval (a.eval 0) == b.eval (a.eval 2)

def hasBad : List Letter → Bool
  | [] => false
  | a :: w => a.collapses || (w.head?.any (badPair a)) || hasBad w

theorem hasBad_cons_cons (a b : Letter) (rest : List Letter) :
    hasBad (a :: b :: rest) = (a.collapses || badPair a b || hasBad (b :: rest)) := rfl

def stripIds (w : List Letter) : List Letter := w.filter (· != .ident)

theorem stripIds_noId (w : List Letter) : Letter.ident ∉ stripIds w := by
  simp [stripIds]

theorem stripIds_run (w : List Letter) (x : State) : run (stripIds w) x = run w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a = .ident
    · subst a
      simpa [stripIds, Letter.eval] using ih x
    · simpa [stripIds, h] using ih (a.eval x)

theorem hasBad_oneImage (word : List Letter) (h : hasBad word = true) : OneImage word := by
  induction word with
  | nil => simp [hasBad] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simpa [hasBad, Letter.collapses, oneImage_iff_endpoints] using h
    | cons b rest =>
      rw [hasBad_cons_cons, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with ((ha | hab) | htail)
      · apply (oneImage_iff_endpoints _).2
        simp [Letter.collapses] at ha
        simp [ha]
      · apply (oneImage_iff_endpoints _).2
        simp [badPair] at hab
        simp [hab]
      · intro x
        change run (b :: rest) (a.eval x) = run (b :: rest) (a.eval 0)
        exact (ih htail _).trans (ih htail _).symm

def lastFrom (first : Letter) : List Letter → Letter
  | [] => first
  | a :: rest => lastFrom a rest

def track (a : Letter) (x : State) : State := if a.eval x = a.eval 0 then 0 else 2

theorem eval_track (a : Letter) (ha : a ≠ .ident) (x : State) :
    a.eval (track a x) = a.eval x := by
  have tables : ∀ (b : Letter) (y : State), b ≠ .ident →
      b.eval (track b y) = b.eval y := by decide
  exact tables a x ha

theorem track_pair (a b : Letter) (ha : a ≠ .ident) (hb : b ≠ .ident)
    (h : badPair a b = false) (x : State) : track b (a.eval x) = track a x := by
  have tables : ∀ (c d : Letter) (y : State), c ≠ .ident → d ≠ .ident →
      badPair c d = false → track d (c.eval y) = track c y := by decide
  exact tables a b x ha hb h

theorem noBad_last (a : Letter) (rest : List Letter) (h : hasBad (a :: rest) = false) :
    (lastFrom a rest).collapses = false := by
  induction rest generalizing a with
  | nil => simpa [hasBad, lastFrom] using h
  | cons b rest ih =>
    apply ih b
    rw [hasBad_cons_cons, Bool.or_eq_false_iff] at h
    exact h.2

theorem noBad_run (a : Letter) (rest : List Letter) (hid : .ident ∉ a :: rest)
    (h : hasBad (a :: rest) = false) (x : State) :
    run (a :: rest) x = (lastFrom a rest).eval (track a x) := by
  induction rest generalizing a x with
  | nil =>
    have ha : a ≠ .ident := fun he => hid (List.mem_cons.mpr (Or.inl he.symm))
    exact (eval_track a ha x).symm
  | cons b rest ih =>
    have ha : a ≠ .ident := fun he => hid (List.mem_cons.mpr (Or.inl he.symm))
    have htail : .ident ∉ b :: rest := fun hm => hid (List.mem_cons.mpr (Or.inr hm))
    have hb : b ≠ .ident := fun he => htail (List.mem_cons.mpr (Or.inl he.symm))
    rw [hasBad_cons_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rw [run_cons, ih b htail h.2 (a.eval x), track_pair a b ha hb h.1.2]
    rfl

theorem normalized_oneImage_iff (w : List Letter) (hid : .ident ∉ w) :
    OneImage w ↔ hasBad w = true := by
  refine ⟨fun hc => ?_, hasBad_oneImage w⟩
  cases hb : hasBad w
  · exfalso
    cases w with
    | nil => exact (by decide : (2 : State) ≠ 0) (hc 2)
    | cons a rest =>
      have ha : a.collapses = false := by
        simp only [hasBad, Bool.or_eq_false_iff] at hb
        exact hb.1.1
      have ht2 : track a 2 = 2 := by
        have hneq : a.eval 2 ≠ a.eval 0 := by
          intro he
          have hc : a.collapses = true := beq_iff_eq.mpr he.symm
          rw [ha] at hc
          contradiction
        simp [track, hneq]
      have badLast := noBad_last a rest hb
      have he := (oneImage_iff_endpoints _).1 hc
      rw [noBad_run a rest hid hb 0, noBad_run a rest hid hb 2, ht2,
        show track a 0 = 0 by simp [track]] at he
      simp [Letter.collapses, he] at badLast
  · rfl

theorem suffix_oneImage_iff_bad (steps : List Letter) (t : ℕ) :
    OneImage (steps.drop t) ↔ hasBad (stripIds (steps.drop t)) = true := by
  rw [← normalized_oneImage_iff _ (stripIds_noId _)]
  simp [OneImage, stripIds_run]

def localFinal (steps : List Letter) (t : ℕ) (x : State) : State :=
  match stripIds (steps.drop t) with
  | [] => x
  | a :: rest => (lastFrom a rest).eval (track a x)

theorem localFinal_correct (steps : List Letter) (t : ℕ) (x : State)
    (h : ¬ OneImage (steps.drop t)) : localFinal steps t x = run (steps.drop t) x := by
  have hh : hasBad (stripIds (steps.drop t)) = false := by
    exact Bool.eq_false_iff.mpr (mt (suffix_oneImage_iff_bad steps t).2 h)
  have hi := stripIds_noId (steps.drop t)
  have hr := stripIds_run (steps.drop t) x
  cases he : stripIds (steps.drop t) with
  | nil => simpa [localFinal, he] using hr
  | cons a rest =>
    rw [he] at hi hh hr
    simpa [localFinal, he, noBad_run a rest hi hh x] using hr

def cutPoint : List Letter → ℕ
  | [] => 0
  | a :: rest =>
    if cutPoint rest = 0 then
      if run (a :: rest) 0 = run (a :: rest) 2 then 1 else 0
    else cutPoint rest + 1

/-- The rank-one suffixes form an initial segment, empty if its cutpoint is zero. -/
theorem lt_cutPoint_iff (steps : List Letter) (t : ℕ) :
    t < cutPoint steps ↔ OneImage (steps.drop t) := by
  induction steps generalizing t with
  | nil => simp [cutPoint, oneImage_iff_endpoints]
  | cons a rest ih =>
    by_cases hc : cutPoint rest = 0
    · cases t with
      | zero =>
        simp only [cutPoint, hc, ite_true, List.drop_zero, oneImage_iff_endpoints]
        split <;> simp_all
      | succ t =>
        have hn : ¬ OneImage (rest.drop t) := by rw [← ih, hc]; omega
        have hnCut : ¬ t + 1 < cutPoint (a :: rest) := by
          simp only [cutPoint, hc, ite_true]
          split <;> omega
        exact iff_of_false hnCut (by simpa using hn)
    · have hz : OneImage rest := by simpa using (ih 0).1 (by omega)
      cases t with
      | zero =>
        simpa [cutPoint, hc, OneImage] using fun x => (hz (a.eval x)).trans (hz (a.eval 0)).symm
      | succ t => simpa [cutPoint, hc] using ih t

structure Probe where
  layer : ℕ
  state : State

def greatest (steps : List Letter) (allowed : State → Bool) (p : Probe) : Bool :=
  allowed (run (steps.drop p.layer) p.state)

def localAccept (steps : List Letter) (allowed : State → Bool) (p : Probe) : Bool :=
  allowed (localFinal steps p.layer p.state)

def thresholdAccept (proxy : Probe → Bool) (c : ℕ) (p : Probe) : Bool :=
  proxy p || decide (p.layer < c)

theorem greatest_eq_threshold (steps : List Letter) (allowed : State → Bool)
    (start : State) (safe : allowed (run steps start) = true) (p : Probe) :
    greatest steps allowed p = thresholdAccept (localAccept steps allowed) (cutPoint steps) p := by
  by_cases ht : p.layer < cutPoint steps
  · have h := (lt_cutPoint_iff steps p.layer).1 ht
    have heq : run (steps.drop p.layer) p.state = run steps start := by
      conv_rhs => rw [← List.take_append_drop p.layer steps, run_append]
      exact (h _).trans (h _).symm
    simp [greatest, thresholdAccept, ht, heq, safe]
  · have h := mt (lt_cutPoint_iff steps p.layer).2 ht
    simp [greatest, thresholdAccept, localAccept, ht, localFinal_correct steps p.layer p.state h]

def select (proxy : Probe → Bool) (p q : Probe) : Probe :=
  if proxy p then p else if proxy q then q else if p.layer ≤ q.layer then p else q

theorem select_returns_input (proxy : Probe → Bool) (p q : Probe) :
    select proxy p q = p ∨ select proxy p q = q := by
  unfold select
  split <;> (try split) <;> (try split) <;> simp

/-- The selector needs the local tests and the two layer addresses only. -/
theorem select_threshold (proxy : Probe → Bool) (c : ℕ) (p q : Probe) :
    thresholdAccept proxy c (select proxy p q) =
      (thresholdAccept proxy c p || thresholdAccept proxy c q) := by
  by_cases hp : proxy p = true <;> by_cases hq : proxy q = true
  · simp [select, thresholdAccept, hp, hq]
  · simp [select, thresholdAccept, hp]
  · simp [select, thresholdAccept, hp, hq]
  · by_cases hle : p.layer ≤ q.layer
    · by_cases ht : p.layer < c
      · simp [select, thresholdAccept, hp, hq, hle, ht]
      · have hu : ¬ q.layer < c := by omega
        simp [select, thresholdAccept, hp, hq, hle, ht, hu]
    · by_cases ht : q.layer < c
      · simp [select, thresholdAccept, hp, hq, hle, ht]
      · have hu : ¬ p.layer < c := by omega
        simp [select, thresholdAccept, hp, hq, hle, ht, hu]

theorem select_greatest (steps : List Letter) (allowed : State → Bool)
    (start : State) (safe : allowed (run steps start) = true) (p q : Probe) :
    greatest steps allowed (select (localAccept steps allowed) p q) =
      (greatest steps allowed p || greatest steps allowed q) := by
  simpa only [← greatest_eq_threshold steps allowed start safe] using
    select_threshold (localAccept steps allowed) (cutPoint steps) p q

def Propagates (cut : ℕ → State → Prop) (t : ℕ) : List Letter → Prop
  | [] => True
  | a :: rest => (∀ q, cut t q → cut (t + 1) (a.eval q)) ∧ Propagates cut (t + 1) rest

theorem propagates_append (cut : ℕ → State → Prop) (pre post : List Letter) (t : ℕ) :
    Propagates cut t (pre ++ post) ↔
      Propagates cut t pre ∧ Propagates cut (t + pre.length) post := by
  induction pre generalizing t with
  | nil => simp [Propagates]
  | cons a pre ih =>
    simp only [List.cons_append, Propagates, ih, List.length_cons, and_assoc]
    rw [show t + 1 + pre.length = t + (pre.length + 1) by omega]

theorem follows_word {cut : ℕ → State → Prop} {t : ℕ} {steps : List Letter}
    (h : Propagates cut t steps) {q : State} (accept : cut t q) :
    cut (t + steps.length) (run steps q) := by
  induction steps generalizing t q with
  | nil => simpa using accept
  | cons a rest ih =>
    have after := ih h.2 (h.1 q accept)
    simpa only [run_cons, List.length_cons,
      show t + 1 + rest.length = t + (rest.length + 1) by omega] using after

def IsCut (steps : List Letter) (allowed : State → Bool) (start : State)
    (cut : ℕ → State → Prop) : Prop :=
  cut 0 start ∧ (∀ q, cut steps.length q → allowed q = true) ∧ Propagates cut 0 steps

theorem greatest_propagates_from (steps : List Letter) (allowed : State → Bool)
    (rest : List Letter) (t : ℕ) (ht : steps.drop t = rest) :
    Propagates (fun k q => greatest steps allowed ⟨k, q⟩ = true) t rest := by
  induction rest generalizing t with
  | nil => trivial
  | cons a rest ih =>
    have hnext : steps.drop (t + 1) = rest := by
      simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero, Nat.add_comm] using
        congrArg (List.drop 1) ht
    refine ⟨?_, ih (t + 1) hnext⟩
    intro q
    simp only [greatest, ht, hnext, run_cons, imp_self]

theorem greatest_isCut (steps : List Letter) (allowed : State → Bool) (start : State)
    (safe : allowed (run steps start) = true) :
    IsCut steps allowed start (fun t q => greatest steps allowed ⟨t, q⟩ = true) := by
  refine ⟨by simpa [greatest] using safe, ?_, greatest_propagates_from steps allowed steps 0 rfl⟩
  intro q
  simp [greatest]

theorem cut_le_greatest {steps : List Letter} {allowed : State → Bool} {start : State}
    {cut : ℕ → State → Prop} (valid : IsCut steps allowed start cut) (p : Probe)
    (bound : p.layer ≤ steps.length) (hp : cut p.layer p.state) :
    greatest steps allowed p = true := by
  have split : Propagates cut 0 (steps.take p.layer ++ steps.drop p.layer) := by
    simpa using valid.2.2
  have tail := ((propagates_append cut _ _ 0).1 split).2
  have htake : (steps.take p.layer).length = p.layer := by simp [Nat.min_eq_left bound]
  rw [Nat.zero_add, htake] at tail
  have hfinish := follows_word tail hp
  have endLayer : p.layer + (steps.drop p.layer).length = steps.length := by
    simp only [List.length_drop]
    omega
  rw [endLayer] at hfinish
  exact valid.2.1 _ hfinish

namespace LexReplay

abbrev Flags := List Bool
abbrev Rows := List Flags

def good (flags : Flags) : Bool := !(flags.any id)
def blockGood (rows : Rows) : Bool := rows.any good

def scanChecks (a : Letter) (flags : Flags) : List Letter :=
  flags.map fun failed => if failed then a else .ident

theorem scan_fixed (a : Letter) (flags : Flags) (x : State) (fixes : a.eval x = x) :
    run (scanChecks a flags) x = x := by
  induction flags with
  | nil => rfl
  | cons flag rest ih => cases flag <;> simpa [scanChecks, fixes] using ih

theorem scan_moves (a : Letter) (flags : Flags) (x y : State)
    (moves : a.eval x = y) (fixes : a.eval y = y) :
    run (scanChecks a flags) x = if flags.any id then y else x := by
  induction flags with
  | nil => rfl
  | cons flag rest ih =>
    cases flag
    · simpa [scanChecks] using ih
    · simpa [scanChecks, moves] using scan_fixed a rest y fixes

def upperRow (flags : Flags) : List Letter := [.a112] ++ scanChecks .a002 flags ++ [.a022]
def lowerRow (flags : Flags) : List Letter := [.a011] ++ scanChecks .a022 flags ++ [.a002]

theorem upperRow_fixes (flags : Flags) : run (upperRow flags) 2 = 2 := by
  simp only [upperRow, run_append, run_cons, run_nil]
  change Letter.a022.eval (run (scanChecks .a002 flags) 2) = 2
  rw [scan_fixed .a002 flags 2 (by decide)]
  decide

theorem lowerRow_fixes (flags : Flags) : run (lowerRow flags) 0 = 0 := by
  simp only [lowerRow, run_append, run_cons, run_nil]
  change Letter.a002.eval (run (scanChecks .a022 flags) 0) = 0
  rw [scan_fixed .a022 flags 0 (by decide)]
  decide

theorem upperRow_writes (flags : Flags) : run (upperRow flags) 0 = if good flags then 2 else 0 := by
  simp only [upperRow, run_append, run_cons, run_nil]
  change Letter.a022.eval (run (scanChecks .a002 flags) 1) = _
  rw [scan_moves .a002 flags 1 0 (by decide) (by decide)]
  cases h : flags.any id <;> simp [good, h] <;> decide

theorem lowerRow_writes (flags : Flags) : run (lowerRow flags) 2 = if good flags then 0 else 2 := by
  simp only [lowerRow, run_append, run_cons, run_nil]
  change Letter.a002.eval (run (scanChecks .a022 flags) 1) = _
  rw [scan_moves .a022 flags 1 2 (by decide) (by decide)]
  cases h : flags.any id <;> simp [good, h] <;> decide

theorem scan_rows (writer : Flags → List Letter) (src dst : State)
    (fixes : ∀ flags, run (writer flags) dst = dst)
    (moves : ∀ flags, run (writer flags) src = if good flags then dst else src)
    (rows : Rows) :
    run (rows.flatMap writer) src = (if blockGood rows then dst else src) ∧
      run (rows.flatMap writer) dst = dst := by
  induction rows with
  | nil => simp [blockGood]
  | cons flags rest ih =>
    simp only [List.flatMap_cons, run_append, fixes, moves, ih.2]
    cases h : good flags <;> simp [blockGood, h, ih.1, ih.2]

def upperPass (rows : Rows) : List Letter := rows.flatMap upperRow
def lowerPass (rows : Rows) : List Letter := rows.flatMap lowerRow
def block (rows : Rows) : List Letter := upperPass rows ++ lowerPass rows
def blocks (rows : List Rows) : List Letter := rows.flatMap block

theorem upperPass_result (rows : Rows) :
    run (upperPass rows) 0 = (if blockGood rows then 2 else 0) ∧ run (upperPass rows) 2 = 2 :=
  scan_rows upperRow 0 2 upperRow_fixes upperRow_writes rows

theorem lowerPass_result (rows : Rows) :
    run (lowerPass rows) 2 = (if blockGood rows then 0 else 2) ∧ run (lowerPass rows) 0 = 0 :=
  scan_rows lowerRow 2 0 lowerRow_fixes lowerRow_writes rows

theorem block_zero (rows : Rows) : run (block rows) 0 = 0 := by
  cases h : blockGood rows <;>
    simp [block, run_append, (upperPass_result rows).1, (lowerPass_result rows).1,
      (lowerPass_result rows).2, h]

theorem blocks_zero (rows : List Rows) : run (blocks rows) 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons a rest ih => simpa [blocks, run_append, block_zero] using ih

theorem blocks_two_of_no_good (rows : List Rows)
    (none : ∀ r ∈ rows, blockGood r = false) : run (blocks rows) 2 = 2 := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have ha := none a List.mem_cons_self
    have htail := ih fun r hr => none r (List.mem_cons_of_mem _ hr)
    simpa [blocks, block, run_append, (upperPass_result a).2, (lowerPass_result a).1, ha] using htail

def probePrefix (prior : List Rows) (rows : Rows) : List Letter :=
  [.a001, .a002] ++ blocks prior ++ upperPass rows

theorem rank_two_prefix (q : State) : run [.a001, .a002] q = 0 := by
  fin_cases q <;> decide

def probeSuffix (rows : Rows) (later : List Rows) : List Letter :=
  lowerPass rows ++ blocks later

theorem replay_terminal_zero (prior : List Rows) (rows : Rows) (later : List Rows) (q : State) :
    run (probePrefix prior rows ++ probeSuffix rows later) q = 0 := by
  simp only [probePrefix, probeSuffix, run_append, rank_two_prefix, blocks_zero]
  simpa only [block, run_append] using
    (congrArg (run (blocks later)) (block_zero rows)).trans (blocks_zero later)

/-- A negative row needs only that subsequent blocks also have no good candidate. -/
theorem replay_probe_forced (prior : List Rows) (rows : Rows) (later : List Rows)
    (initialSegment : blockGood rows = false → ∀ r ∈ later, blockGood r = false)
    (cut : ℕ → State → Prop)
    (valid : IsCut (probePrefix prior rows ++ probeSuffix rows later) (· != 2) 0 cut) :
    cut (probePrefix prior rows).length 2 ↔ blockGood rows = true := by
  have split := (propagates_append cut (probePrefix prior rows) (probeSuffix rows later) 0).1 valid.2.2
  cases h : blockGood rows
  · have reject : ¬ cut (probePrefix prior rows).length 2 := by
      intro accepted
      have follows := follows_word (by simpa using split.2) accepted
      have atEnd : run (probeSuffix rows later) 2 = 2 := by
        simp [probeSuffix, run_append, (lowerPass_result rows).1, h,
          blocks_two_of_no_good later (initialSegment h)]
      rw [atEnd, ← List.length_append] at follows
      exact (by decide : ¬ ((2 : State) != 2) = true) (valid.2.1 2 follows)
    simp [reject]
  · have follows := follows_word split.1 valid.1
    have atProbe : run (probePrefix prior rows) 0 = 2 := by
      simp only [probePrefix, run_append, rank_two_prefix, blocks_zero,
        (upperPass_result rows).1, h, ite_true]
    simpa [atProbe] using follows

end LexReplay

end WidthThreeSuffixSelector
