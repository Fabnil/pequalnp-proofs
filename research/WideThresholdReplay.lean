import Mathlib
import OrderedSuffixRankCut

namespace WideThresholdReplay

open PEqualNP.ResolutionCover.SliceComparator.OrderedSuffixRankCut

variable {Q : Type}

abbrev Word (Q : Type) := List (Q → Q)

theorem greatest_eq_rank_test [DecidableEq Q] [Fintype Q]
    (steps : Word Q) (starts forbidden : Finset Q) (r t : ℕ) (q : Q)
    (enough : r ≤ (terminalImage steps starts).card)
    (safe : Disjoint (terminalImage steps starts) forbidden) (proxy : Prop)
    (correct : r < (suffixImage steps t).card →
      (proxy ↔ run (steps.drop t) q ∉ forbidden)) :
    (run (steps.drop t) q ∉ forbidden) ↔ proxy ∨ (suffixImage steps t).card ≤ r := by
  by_cases h : (suffixImage steps t).card ≤ r
  · have allowed : run (steps.drop t) q ∉ forbidden := by
      intro bad
      exact (Nat.not_lt_of_ge h) (suffix_rank_large_of_forbidden enough safe ⟨q, bad⟩)
    simp [allowed, h]
  · simpa [h] using (correct (Nat.lt_of_not_ge h)).symm

theorem suffix_cutpoint [DecidableEq Q] [Fintype Q] (steps : Word Q) (r : ℕ)
    (hr : r < Fintype.card Q) :
    ∃ c ≤ steps.length, ∀ t, (suffixImage steps t).card ≤ r ↔ t < c := by
  let low := (Finset.range steps.length).filter fun t => (suffixImage steps t).card ≤ r
  let c := low.sup fun t => t + 1
  refine ⟨c, Finset.sup_le fun i hi => Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1), ?_⟩
  intro t
  constructor
  · intro ht
    have hbound : t < steps.length := by
      by_contra! beyond
      have dropEmpty : steps.drop t = [] := List.drop_eq_nil_of_le beyond
      have runEmpty : run ([] : Word Q) = id := rfl
      have impossible : Fintype.card Q ≤ r := by simpa [suffixImage, dropEmpty, runEmpty] using ht
      exact (Nat.not_le_of_gt hr) impossible
    have member : t ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound, ht⟩
    exact Finset.le_sup (f := fun i => i + 1) member
  · intro ht
    have nonempty : low.Nonempty := by
      by_contra! h
      have hz : c = 0 := by simp [c, h]
      omega
    obtain ⟨i, hi, hc⟩ := Finset.exists_mem_eq_sup low nonempty (fun i => i + 1)
    change c = i + 1 at hc
    have hti : t ≤ i := by omega
    exact (Finset.card_le_card (suffixImage_mono steps hti)).trans (Finset.mem_filter.mp hi).2

/-- One cutpoint works for every state and layer, with a proxy only on large suffixes. -/
theorem common_greatest_threshold [DecidableEq Q] [Fintype Q]
    (steps : Word Q) (starts forbidden : Finset Q) (r : ℕ) (hr : r < Fintype.card Q)
    (enough : r ≤ (terminalImage steps starts).card)
    (safe : Disjoint (terminalImage steps starts) forbidden) (proxy : ℕ → Q → Prop)
    (correct : ∀ t q, r < (suffixImage steps t).card →
      (proxy t q ↔ run (steps.drop t) q ∉ forbidden)) :
    ∃ c ≤ steps.length, ∀ t q,
      (run (steps.drop t) q ∉ forbidden) ↔ proxy t q ∨ t < c := by
  obtain ⟨c, bounded, hc⟩ := suffix_cutpoint steps r hr
  refine ⟨c, bounded, fun t q => ?_⟩
  rw [← hc t]
  exact greatest_eq_rank_test steps starts forbidden r t q enough safe (proxy t q) (correct t q)

namespace AnchoredWriter

variable {k : ℕ}

abbrev Scratch (k : ℕ) := Fin (k + 1)
abbrev Register (k : ℕ) := Fin (k + 2)

def top (k : ℕ) : Register k := Fin.last (k + 1)

theorem mono_lastCases {n : ℕ} {Y : Type} [LinearOrder Y] (g : Fin n → Y) (high : Y)
    (hg : Monotone g) (bound : ∀ i, g i ≤ high) : Monotone (Fin.lastCases high g) := by
  intro x y
  refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
  · simp
  · intro h
    exact ((Fin.castSucc_lt_last j).not_ge h).elim
  · simpa using fun _ : i.castSucc ≤ Fin.last n => bound i
  · simpa using fun h : i ≤ j => hg h

theorem mono_cases {n : ℕ} {Y : Type} [LinearOrder Y] (g : Fin n → Y) (low : Y)
    (hg : Monotone g) (bound : ∀ i, low ≤ g i) : Monotone (Fin.cases low g) := by
  intro x y
  refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
  · simp
  · simpa using fun _ : (0 : Fin (n + 1)) ≤ j.succ => bound j
  · intro h
    exact ((Fin.succ_pos i).not_ge h).elim
  · simpa using fun h : i ≤ j => hg h

def topLift (f : Scratch k → Scratch k) : Register k → Register k :=
  Fin.lastCases (top k) fun x => (f x).castSucc

def bottomLift (f : Scratch k → Scratch k) : Register k → Register k :=
  Fin.cases 0 fun x => (f x).succ

def endpoint (k : ℕ) (b : Bool) : Register k := if b then top k else 0

theorem endpoint_mono (k : ℕ) : Monotone (endpoint k) := by
  intro a b h
  cases a <;> cases b <;> simp [endpoint]
  exact ((by decide : ¬ true ≤ false) h).elim

def upperEmit (bit : Scratch k → Bool) : Register k → Register k :=
  Fin.lastCases (top k) (endpoint k ∘ bit)

def lowerEmit (bit : Scratch k → Bool) : Register k → Register k :=
  Fin.cases 0 (endpoint k ∘ bit)

theorem topLift_mono {f : Scratch k → Scratch k} (hf : Monotone f) : Monotone (topLift f) :=
  mono_lastCases _ _ (fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr (hf h)) (fun _ => Fin.le_last _)

theorem bottomLift_mono {f : Scratch k → Scratch k} (hf : Monotone f) : Monotone (bottomLift f) :=
  mono_cases _ _ (fun _ _ h => by simpa using hf h) (fun _ => Fin.zero_le _)

theorem upperEmit_mono {bit : Scratch k → Bool} (hb : Monotone bit) : Monotone (upperEmit bit) :=
  mono_lastCases _ _ ((endpoint_mono k).comp hb) (fun _ => Fin.le_last _)

theorem lowerEmit_mono {bit : Scratch k → Bool} (hb : Monotone bit) : Monotone (lowerEmit bit) :=
  mono_cases _ _ ((endpoint_mono k).comp hb) (fun _ => Fin.zero_le _)

theorem run_map_commute {X Y : Type} (lift : (X → X) → Y → Y) (embed : X → Y)
    (commute : ∀ f x, lift f (embed x) = embed (f x)) (steps : Word X) (x : X) :
    run (steps.map lift) (embed x) = embed (run steps x) := by
  induction steps generalizing x with
  | nil => rfl
  | cons f steps ih =>
    change run (steps.map lift) (lift f (embed x)) = embed (run steps (f x))
    rw [commute, ih]

theorem run_fixed (steps : Word Q) (x : Q) (h : ∀ f ∈ steps, f x = x) : run steps x = x := by
  induction steps with
  | nil => rfl
  | cons f steps ih =>
    change run steps (f x) = x
    rw [h f List.mem_cons_self]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

structure ScratchProgram (k : ℕ) where
  initial : Scratch k
  steps : Word (Scratch k)
  output : Scratch k → Bool
  ordered : ∀ f ∈ steps, Monotone f
  output_mono : Monotone output

def ScratchProgram.result (p : ScratchProgram k) : Bool := p.output (run p.steps p.initial)

def upperWord (p : ScratchProgram k) : Word (Register k) :=
  topLift (fun _ => p.initial) :: (p.steps.map topLift ++ [upperEmit p.output])

def lowerWord (p : ScratchProgram k) : Word (Register k) :=
  bottomLift (fun _ => p.initial) :: (p.steps.map bottomLift ++ [lowerEmit p.output])

theorem upperWord_ordered (p : ScratchProgram k) : ∀ f ∈ upperWord p, Monotone f := by
  intro f hf
  simp only [upperWord, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | ⟨g, inSteps, rfl⟩ | rfl
  · exact topLift_mono (monotone_const)
  · exact topLift_mono (p.ordered g inSteps)
  · exact upperEmit_mono p.output_mono

theorem lowerWord_ordered (p : ScratchProgram k) : ∀ f ∈ lowerWord p, Monotone f := by
  intro f hf
  simp only [lowerWord, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | ⟨g, inSteps, rfl⟩ | rfl
  · exact bottomLift_mono (monotone_const)
  · exact bottomLift_mono (p.ordered g inSteps)
  · exact lowerEmit_mono p.output_mono

theorem upperWord_high (p : ScratchProgram k) : run (upperWord p) (top k) = top k := by
  apply run_fixed
  intro f hf
  simp only [upperWord, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | ⟨g, _, rfl⟩ | rfl <;> simp [topLift, upperEmit, top]

theorem lowerWord_low (p : ScratchProgram k) : run (lowerWord p) 0 = 0 := by
  apply run_fixed
  intro f hf
  simp only [lowerWord, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | ⟨g, _, rfl⟩ | rfl <;> simp [bottomLift, lowerEmit]

/-- The phase with one reserved top state costs exactly `k + 2` states. -/
theorem upperWord_low (p : ScratchProgram k) : run (upperWord p) 0 = endpoint k p.result := by
  have initial : topLift (fun _ => p.initial) 0 = p.initial.castSucc := by
    change topLift (fun _ => p.initial) ((0 : Scratch k).castSucc) = _
    rw [topLift, Fin.lastCases_castSucc]
  change run (p.steps.map topLift ++ [upperEmit p.output]) (topLift (fun _ => p.initial) 0) = _
  rw [run_append, initial, run_map_commute topLift Fin.castSucc (by simp [topLift])]
  change upperEmit p.output (run p.steps p.initial).castSucc = _
  simp [upperEmit, ScratchProgram.result]

/-- The dual phase reserves the bottom state, with the same number of scratch states. -/
theorem lowerWord_high (p : ScratchProgram k) : run (lowerWord p) (top k) = endpoint k p.result := by
  have initial : bottomLift (fun _ => p.initial) (top k) = p.initial.succ := by
    change bottomLift (fun _ => p.initial) (Fin.last k).succ = _
    rw [bottomLift, Fin.cases_succ]
  change run (p.steps.map bottomLift ++ [lowerEmit p.output]) (bottomLift (fun _ => p.initial) (top k)) = _
  rw [run_append, initial, run_map_commute bottomLift Fin.succ (by simp [bottomLift])]
  change lowerEmit p.output (run p.steps p.initial).succ = _
  simp [lowerEmit, ScratchProgram.result]

end AnchoredWriter

theorem cut_follows_interval [DecidableEq Q] [Fintype Q] {steps : Word Q}
    {starts forbidden : Finset Q} {cut : ℕ → Finset Q} (valid : IsCut steps starts forbidden cut)
    {a t : ℕ} (lower : a ≤ t) (upper : t ≤ steps.length) {q : Q} (accept : q ∈ cut a) :
    interval steps a t q ∈ cut t := by
  induction t with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simpa using accept
  | succ t ih =>
    by_cases ha : a = t + 1
    · subst a
      simpa using accept
    · have hbefore : a ≤ t := by omega
      have hstep : t < steps.length := by omega
      rw [interval_next hbefore hstep]
      exact valid.step t hstep (ih hbefore (by omega))

theorem cut_follows_segment [DecidableEq Q] [Fintype Q] (pre segment post : Word Q)
    {starts forbidden : Finset Q} {cut : ℕ → Finset Q}
    (valid : IsCut (pre ++ segment ++ post) starts forbidden cut) {q : Q}
    (accept : q ∈ cut pre.length) : run segment q ∈ cut (pre.length + segment.length) := by
  have along := cut_follows_interval valid (Nat.le_add_right pre.length segment.length)
    (by simp) accept
  simpa [interval, List.append_assoc] using along

namespace LexReplay

open AnchoredWriter

structure Row (k : ℕ) where
  positive : ScratchProgram k
  dual : ScratchProgram k
  complement : dual.result = !positive.result

variable {k : ℕ}

def blockGood (rows : List (Row k)) : Bool := rows.any fun r => r.positive.result

theorem scan_rows (writer : Row k → Word (Register k)) (src dst : Register k)
    (fixes : ∀ row, run (writer row) dst = dst)
    (moves : ∀ row, run (writer row) src = if row.positive.result then dst else src)
    (rows : List (Row k)) :
    run (rows.flatMap writer) src = (if blockGood rows then dst else src) ∧
      run (rows.flatMap writer) dst = dst := by
  induction rows with
  | nil => simp [blockGood, run]
  | cons row rest ih =>
    simp only [List.flatMap_cons, run_append, fixes, moves, ih.2]
    cases h : row.positive.result <;> simp [blockGood, h, ih.1, ih.2]

def upperPass (rows : List (Row k)) : Word (Register k) :=
  rows.flatMap fun r => upperWord r.positive

def lowerPass (rows : List (Row k)) : Word (Register k) :=
  rows.flatMap fun r => lowerWord r.dual

theorem upperPass_result (rows : List (Row k)) :
    run (upperPass rows) 0 = (if blockGood rows then top k else 0) ∧
      run (upperPass rows) (top k) = top k :=
  scan_rows (fun r => upperWord r.positive) 0 (top k)
    (fun r => upperWord_high r.positive) (fun r => upperWord_low r.positive) rows

theorem lowerPass_result (rows : List (Row k)) :
    run (lowerPass rows) (top k) = (if blockGood rows then 0 else top k) ∧
      run (lowerPass rows) 0 = 0 := by
  apply scan_rows (fun r => lowerWord r.dual) (top k) 0 (fun r => lowerWord_low r.dual) _ rows
  intro r
  rw [lowerWord_high, r.complement]
  cases r.positive.result <;> rfl

def block (rows : List (Row k)) : Word (Register k) := upperPass rows ++ lowerPass rows
def blocks (rows : List (List (Row k))) : Word (Register k) := rows.flatMap block

theorem block_zero (rows : List (Row k)) : run (block rows) 0 = 0 := by
  cases h : blockGood rows <;>
    simp [block, run_append, (upperPass_result rows).1, (lowerPass_result rows).1,
      (lowerPass_result rows).2, h]

theorem blocks_zero (rows : List (List (Row k))) : run (blocks rows) 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons a rest ih => simpa [blocks, run_append, block_zero] using ih

theorem blocks_high_of_no_good (rows : List (List (Row k)))
    (none : ∀ r ∈ rows, blockGood r = false) : run (blocks rows) (top k) = top k := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have ha := none a List.mem_cons_self
    have htail := ih fun r hr => none r (List.mem_cons_of_mem _ hr)
    simpa [blocks, block, run_append, (upperPass_result a).2,
      (lowerPass_result a).1, ha] using htail

def probePrefix (prior : List (List (Row k))) (rows : List (Row k)) : Word (Register k) :=
  [fun _ => 0] ++ blocks prior ++ upperPass rows

def probeSuffix (rows : List (Row k)) (later : List (List (Row k))) : Word (Register k) :=
  lowerPass rows ++ blocks later

theorem replay_terminal_zero (prior : List (List (Row k))) (rows : List (Row k))
    (later : List (List (Row k))) (q : Register k) :
    run (probePrefix prior rows ++ probeSuffix rows later) q = 0 := by
  have zero : run [fun _ => 0] q = 0 := rfl
  simp only [probePrefix, probeSuffix, run_append, zero, blocks_zero]
  simpa only [block, run_append] using
    (congrArg (run (blocks later)) (block_zero rows)).trans (blocks_zero later)

/-- All coherent cuts agree at the probe when no successful block follows a failed one. -/
theorem replay_probe_forced (prior : List (List (Row k))) (rows : List (Row k))
    (later : List (List (Row k)))
    (initialSegment : blockGood rows = false → ∀ r ∈ later, blockGood r = false)
    (cut : ℕ → Finset (Register k))
    (valid : IsCut (probePrefix prior rows ++ probeSuffix rows later) {0} {top k} cut) :
    top k ∈ cut (probePrefix prior rows).length ↔ blockGood rows = true := by
  cases h : blockGood rows
  · have reject : top k ∉ cut (probePrefix prior rows).length := by
      intro accept
      have along := cut_follows_segment (probePrefix prior rows) (probeSuffix rows later) []
        (by simpa using valid) accept
      have atEnd : run (probeSuffix rows later) (top k) = top k := by
        simp [probeSuffix, run_append, (lowerPass_result rows).1, h,
          blocks_high_of_no_good later (initialSegment h)]
      rw [atEnd, ← List.length_append] at along
      exact Finset.disjoint_left.mp valid.rejects along (Finset.mem_singleton_self _)
    simp [reject]
  · have start : (0 : Register k) ∈ cut 0 := valid.accepts (Finset.mem_singleton_self _)
    have along := cut_follows_segment [] (probePrefix prior rows) (probeSuffix rows later) valid start
    have atProbe : run (probePrefix prior rows) 0 = top k := by
      have zero : run [fun _ => 0] (0 : Register k) = 0 := rfl
      simp only [probePrefix, run_append, zero, blocks_zero, (upperPass_result rows).1, h, ite_true]
    simpa [atProbe] using along

end LexReplay

end WideThresholdReplay
