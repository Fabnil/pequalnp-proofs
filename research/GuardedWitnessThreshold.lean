import CutWitnessSearch

namespace PEqualNP.ResolutionCover.SliceComparator.GuardedWitnessThreshold

open CutWitnessSearch (Word value value_lt)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

/-- D receives the two guard bits and the existence bits of the two successors. -/
def existenceStep (guard childD : Bool → Bool) : Bool :=
  (guard false && childD false) || (guard true && childD true)

/-- Q receives the same two guard bits, the two kinds of successor values, and
address rails with the complemented bit at `false` and the original at `true`. -/
def thresholdStep (guard childD childQ addressRails : Bool → Bool) : Bool :=
  (addressRails false && ((guard false && childQ false) || (guard true && childD true))) ||
    (addressRails true && (guard true && childQ true))

/-- A fixed guarded two-choice program. Layer state types may differ, and the
two transitions to the next layer depend only on the state and chosen bit. -/
inductive Program (α : Type) : ℕ → Type → Type 1 where
  | terminal {σ : Type} : Program α 0 σ
  | step {p : ℕ} {σ τ : Type} (guard : α → σ → Bool → Bool)
      (next : σ → Bool → τ) (rest : Program α p τ) : Program α (p + 1) σ

variable {α σ : Type} {p : ℕ}

def Program.accepts : {p : ℕ} → {σ : Type} → Program α p σ → α → σ → Word p → Bool
  | _, _, .terminal, _, _, _ => true
  | _, _, .step guard next rest, x, q, w =>
    guard x q (w 0) && rest.accepts x (next q (w 0)) (Fin.tail w)

def Program.any : {p : ℕ} → {σ : Type} → Program α p σ → α → σ → Bool
  | _, _, .terminal, _, _ => true
  | _, _, .step guard next rest, x, q =>
    existenceStep (guard x q) (fun b => rest.any x (next q b))

def Program.threshold : {p : ℕ} → {σ : Type} → Program α p σ → α → σ → Word p → Bool
  | _, _, .terminal, _, _, _ => true
  | _, _, .step guard next rest, x, q, a =>
    thresholdStep (guard x q) (fun b => rest.any x (next q b))
      (fun b => rest.threshold x (next q b) (Fin.tail a)) (fun b => if b then a 0 else !(a 0))

private theorem split_word {P : Word (p + 1) → Prop} :
    (∃ w, P w) ↔ (∃ w, P (Fin.cons false w)) ∨ (∃ w, P (Fin.cons true w)) := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← Fin.cons_self_tail w] at hw
    cases head : w 0
    · exact Or.inl ⟨Fin.tail w, by simpa only [head] using hw⟩
    · exact Or.inr ⟨Fin.tail w, by simpa only [head] using hw⟩
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · exact ⟨Fin.cons false w, hw⟩
    · exact ⟨Fin.cons true w, hw⟩

private theorem value_le_cons (b c : Bool) (a w : Word p) :
    value (Fin.cons b a) ≤ value (Fin.cons c w) ↔
      (b = false ∧ c = true) ∨ (b = c ∧ value a ≤ value w) := by
  have boundA := value_lt a
  have boundW := value_lt w
  simp only [CutWitnessSearch.value_cons]
  cases b <;> cases c <;> simp <;> omega

/-- The unrestricted wire is the existence of a word passing all remaining guards. -/
theorem Program.any_iff (program : Program α p σ) (x : α) (q : σ) :
    program.any x q = true ↔ ∃ w : Word p, program.accepts x q w = true := by
  induction program with
  | terminal =>
    exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => rfl⟩
  | step guard next rest ih =>
    rw [split_word]
    simp [Program.any, Program.accepts, existenceStep, ih, exists_and_left]

/-- The threshold wire is the existence of a passing word at least as large as
the address in the project's most-significant-bit-first ordering. -/
theorem Program.threshold_iff (program : Program α p σ) (x : α) (q : σ) (a : Word p) :
    program.threshold x q a = true ↔
      ∃ w : Word p, program.accepts x q w = true ∧ value a ≤ value w := by
  induction program with
  | terminal =>
    exact ⟨fun _ => ⟨Fin.elim0, rfl, Nat.le_refl 0⟩, fun _ => rfl⟩
  | step guard next rest ih =>
    rw [split_word]
    have firstBit (b : Bool) (head : a 0 = b) : a = Fin.cons b (Fin.tail a) := by
      rw [← head, Fin.cons_self_tail]
    cases head : a 0
    · rw [firstBit false head]
      simp [-CutWitnessSearch.value_cons, Program.threshold, Program.accepts, thresholdStep, value_le_cons,
        ih, Program.any_iff, exists_and_left, and_assoc]
    · rw [firstBit true head]
      simp [-CutWitnessSearch.value_cons, Program.threshold, Program.accepts, thresholdStep, value_le_cons,
        ih, exists_and_left, and_assoc]

theorem Program.guardedAny_iff (program : Program α p σ) (initial : α → Bool)
    (x : α) (q : σ) :
    (initial x && program.any x q) = true ↔
      ∃ w : Word p, (initial x && program.accepts x q w) = true := by
  simp [program.any_iff, exists_and_left]

theorem Program.guardedThreshold_iff (program : Program α p σ) (initial : α → Bool)
    (x : α) (q : σ) (a : Word p) :
    (initial x && program.threshold x q a) = true ↔
      ∃ w : Word p, (initial x && program.accepts x q w) = true ∧ value a ≤ value w := by
  simp [program.threshold_iff, exists_and_left, and_assoc]

/-- Inputs to a nonterminal state when both address rails and the guard wires
have already been computed. -/
inductive StepPort where
  | guard (branch : Bool)
  | childD (branch : Bool)
  | childQ (branch : Bool)
  | address (positive : Bool)

def stepWires (input : StepPort → Bool) (threshold : Bool) : Bool :=
  if threshold then thresholdStep (input ∘ StepPort.guard) (input ∘ StepPort.childD)
    (input ∘ StepPort.childQ) (input ∘ StepPort.address)
  else existenceStep (input ∘ StepPort.guard) (input ∘ StepPort.childD)

/-- A state with guards and address rails already wired needs four ANDs for
the guarded successor values and five gates for its joint existence/threshold output. -/
theorem cmp_step : Cmp StepPort Bool 9 stepWires := by
  have guarded : Cmp StepPort (Bool × Bool) 4 (fun x k => x (.guard k.2) &&
      x (if k.1 then .childQ k.2 else .childD k.2)) := by
    simpa [Fintype.card_prod] using Cmp.ofBits (s := 1) (fun k : Bool × Bool =>
      Cb.and (Cb.var (.guard k.2 : StepPort)) (Cb.var (if k.1 then .childQ k.2 else .childD k.2)))
  let mid (v : (StepPort ⊕ Bool × Bool) → Bool) (i : Fin 3) : Bool :=
    if i = 0 then v (.inr (false, false)) || v (.inr (false, true))
    else if i = 1 then v (.inr (true, false)) || v (.inr (false, true))
    else v (.inl (.address true)) && v (.inr (true, true))
  have middle : Cmp (StepPort ⊕ Bool × Bool) (Fin 3) 3 mid := by
    suffices ∀ i, Cb (StepPort ⊕ Bool × Bool) 1 (fun v => mid v i) by
      simpa using Cmp.ofBits this
    let wire (k : StepPort ⊕ Bool × Bool) := Cb.var k
    intro i
    fin_cases i
    · exact Cb.or (wire (.inr (false, false))) (wire (.inr (false, true)))
    · exact Cb.or (wire (.inr (true, false))) (wire (.inr (false, true)))
    · exact Cb.and (wire (.inl (.address true))) (wire (.inr (true, true)))
  have low : Cb ((StepPort ⊕ Bool × Bool) ⊕ Fin 3) 1
      (fun v => v (.inl (.inl (.address false))) && v (.inr 1)) :=
    Cb.and (Cb.var _) (Cb.var _)
  have merge : Cb (((StepPort ⊕ Bool × Bool) ⊕ Fin 3) ⊕ Unit) 1
      (fun v => v (.inr ()) || v (.inl (.inr 2))) :=
    Cb.or (Cb.var _) (Cb.var _)
  let outputs (b : Bool) : ((((StepPort ⊕ Bool × Bool) ⊕ Fin 3) ⊕ Unit) ⊕ Unit) :=
    if b then .inr () else .inl (.inl (.inr 0))
  have circuit := Cmp.comp (Cmp.comp (Cmp.comp (Cmp.comp guarded.keep middle.keep)
    (Cmp.keep low)) (Cmp.keep merge)) (Cmp.wire outputs)
  exact circuit.congr (fun x b => by cases b <;> rfl)

/-- States in a layer read from the same pool of existing wires, so fan-out of
successor values, guards, and the address rails is free. -/
theorem cmp_layer {ι σ : Type} [Fintype σ] (ports : σ → StepPort → ι) :
    Cmp ι (σ × Bool) (Fintype.card σ * 9) (fun v q => stepWires (v ∘ ports q.1) q.2) :=
  Cmp.piU (fun q => Cmp.sel (ports q) cmp_step)

end PEqualNP.ResolutionCover.SliceComparator.GuardedWitnessThreshold
