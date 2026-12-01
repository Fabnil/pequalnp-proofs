import LayeredCutGraph
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {h m n L g : ℕ}

/-- Each input port reads a data wire or one of two shared constants. -/
theorem cb_pinInputs {ι κ : Type} {F : (κ → Bool) → Bool}
    (compiled : Cb κ g F) (ports : κ → ι ⊕ Bool) :
    Cb ι (g + 2) (fun x => F (fun k => Sum.elim x (fun b => b) (ports k))) := by
  have constants : Cmp ι Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := ι) (fun b : Bool => Cb.const b)
  have wiring : Cmp ι κ 2 (fun x k => Sum.elim x (fun b => b) (ports k)) := by
    simpa only [Nat.add_zero] using Cmp.comp constants.keep (Cmp.wire ports)
  simpa only [Nat.add_comm 2 g] using Cb.comp wiring compiled

def indexedCutInput (code : Fin (L + 1) → LayeredWord h) (i : Fin (L + 1))
    (state : LayeredWord m) : (Fin h ⊕ Fin m) → Bool :=
  Sum.elim (code i) state

def pinnedCutState (ports : Fin m → Fin n ⊕ Bool) (x : LayeredWord n) : LayeredWord m :=
  fun j => Sum.elim x (fun b => b) (ports j)

/-- The raw circuit takes the encoded layer and the state. Only the codewords
of actual layers constrain its output. -/
structure IndexedCutCircuit (G : LayeredCutGraph m L) (code : Fin (L + 1) → LayeredWord h)
    (g : ℕ) (F : ((Fin h ⊕ Fin m) → Bool) → Bool) : Prop where
  compiled : Cb (Fin h ⊕ Fin m) g F
  valid : LayeredGraphCut G (fun i x => F (indexedCutInput code i x))

theorem cb_indexed_checkpoint {F : ((Fin h ⊕ Fin m) → Bool) → Bool}
    (compiled : Cb (Fin h ⊕ Fin m) g F) (code : Fin (L + 1) → LayeredWord h)
    (i : Fin (L + 1)) (ports : Fin m → Fin n ⊕ Bool) :
    Cb (Fin n) (g + 2) (fun x => F (indexedCutInput code i (pinnedCutState ports x))) := by
  let allPorts : Fin h ⊕ Fin m → Fin n ⊕ Bool := Sum.elim (Sum.inr ∘ code i) ports
  apply (cb_pinInputs compiled allPorts).congr
  intro x
  apply congrArg F
  funext j
  cases j <;> rfl

namespace IndexedCutCircuit

/-- If coherence forces a particular label on a checkpoint slice, a circuit
for the whole cut computes that label after fixing its time and spare ports. -/
theorem cb_of_forced_checkpoint {G : LayeredCutGraph m L}
    {code : Fin (L + 1) → LayeredWord h} {F : ((Fin h ⊕ Fin m) → Bool) → Bool}
    (cut : IndexedCutCircuit G code g F) (i : Fin (L + 1))
    (ports : Fin m → Fin n ⊕ Bool) {label : LayeredWord n → Bool}
    (forced : ∀ c, LayeredGraphCut G c → ∀ x, c i (pinnedCutState ports x) = label x) :
    Cb (Fin n) (g + 2) label :=
  (cb_indexed_checkpoint cut.compiled code i ports).congr (forced _ cut.valid)

/-- A layer address can itself carry input bits. The state and time pins share
the same two constants. -/
theorem cb_of_forced_slice {G : LayeredCutGraph m L}
    {code : Fin (L + 1) → LayeredWord h} {F : ((Fin h ⊕ Fin m) → Bool) → Bool}
    (cut : IndexedCutCircuit G code g F) (layer : LayeredWord n → Fin (L + 1))
    (timePorts : Fin h → Fin n ⊕ Bool) (statePorts : Fin m → Fin n ⊕ Bool)
    (address : ∀ x, pinnedCutState timePorts x = code (layer x))
    {label : LayeredWord n → Bool}
    (forced : ∀ c, LayeredGraphCut G c →
      ∀ x, c (layer x) (pinnedCutState statePorts x) = label x) :
    Cb (Fin n) (g + 2) label := by
  apply (cb_pinInputs cut.compiled (Sum.elim timePorts statePorts)).congr
  intro x
  trans F (indexedCutInput code (layer x) (pinnedCutState statePorts x))
  · apply congrArg F
    funext j
    rcases j with i | i
    · exact congrFun (address x) i
    · rfl
  · exact forced _ cut.valid x

end IndexedCutCircuit

/-- The same bound holds when a circuit is supplied for the checkpoint layer alone. -/
theorem LayeredGraphCut.cb_of_forced_checkpoint {G : LayeredCutGraph m L}
    {c : Fin (L + 1) → LayeredWord m → Bool} (cut : LayeredGraphCut G c) (i : Fin (L + 1))
    (compiled : Cb (Fin m) g (c i)) (ports : Fin m → Fin n ⊕ Bool)
    {label : LayeredWord n → Bool}
    (forced : ∀ c, LayeredGraphCut G c → ∀ x, c i (pinnedCutState ports x) = label x) :
    Cb (Fin n) (g + 2) label :=
  (cb_pinInputs compiled ports).congr (forced _ cut)

end PEqualNP.ResolutionCover.SliceComparator
