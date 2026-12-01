import ReversibleLayeredCut
import ReversiblePebble
import IndexedCutReadout
import Mathlib.Logic.Equiv.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator.ReversibleComputationCut

open ReversibleLayeredCut
open PEqualNP.ReversiblePebble
open PEqualNP.Outside.L_lib_823 (Cb)

open Function in
def result {n w : ℕ} (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) (x : Word n) : Bool :=
  output ((next^[2 ^ k]) (input x))

variable {n w k : ℕ}

abbrev Payload (n w k : ℕ) := Word n × Registers (Fin (k + 2)) w × Bool

/-- Toggle the initial configuration into its bank, retaining the input. -/
def load (input : Word n → Word w) : Equiv.Perm (Payload n w k) :=
  Function.Involutive.toPerm
    (fun p => (p.1, Function.update p.2.1 (inputSlot k)
      (wordXor (p.2.1 (inputSlot k)) (input p.1)), p.2.2)) (by
      intro p
      rcases p with ⟨x, R, bit⟩
      simp [Function.update_idem])

def mark (output : Word w → Bool) : Equiv.Perm (Payload n w k) :=
  Function.Involutive.toPerm
    (fun p => (p.1, p.2.1, p.2.2 ^^ output (p.2.1 (outputSlot k)))) (by
      rintro ⟨x, R, bit⟩
      simp)

def command (next : Word w → Word w) (a : Command (Fin (k + 2))) :
    Equiv.Perm (Payload n w k) :=
  if h : a.1 ≠ a.2 then
    (Equiv.refl _).prodCongr
      ((Function.Involutive.toPerm _ (addTo_involutive next h)).prodCongr (Equiv.refl _))
  else Equiv.refl _

theorem execute_commands (next : Word w → Word w) (cmds : List (Command (Fin (k + 2))))
    (legal : ∀ a ∈ cmds, a.1 ≠ a.2) (p : Payload n w k) :
    execute (cmds.map (command next)) p = (p.1, run next cmds p.2.1, p.2.2) := by
  induction cmds generalizing p with
  | nil => rfl
  | cons a rest ih =>
    have ne := legal a (by simp)
    have step : command next a p = (p.1, addTo next a.1 a.2 p.2.1, p.2.2) := by
      simp only [command, dite_eq_left ne]
      rfl
    rw [List.map_cons, execute, Equiv.trans_apply, step, ih]
    · rfl
    · intro b hb
      exact legal b (List.mem_cons_of_mem _ hb)

def compute (input : Word n → Word w) (next : Word w → Word w) (k : ℕ) :
    List (Equiv.Perm (Payload n w k)) :=
  load input :: (program k).map (command next)

theorem execute_compute (input : Word n → Word w) (next : Word w → Word w) (p : Payload n w k) :
    execute (compute input next k) p =
      (p.1, run next (program k) ((load input p).2.1), p.2.2) := by
  simp only [compute, execute, Equiv.trans_apply]
  rw [execute_commands _ _ (fun _ => program_command_ne k)]
  rfl

/-- Compute, toggle the result bit, then undo every computation step. -/
def block (input : Word n → Word w) (next : Word w → Word w) (output : Word w → Bool)
    (k : ℕ) : List (Equiv.Perm (Payload n w k)) :=
  let prefixSteps := compute input next k
  prefixSteps ++ [mark output] ++ prefixSteps.reverse.map Equiv.symm

theorem execute_reverse {α : Type*} (steps : List (Equiv.Perm α)) :
    execute (steps.reverse.map Equiv.symm) = (execute steps).symm := by
  apply Equiv.ext
  intro x
  have cancel : (execute (steps.reverse.map Equiv.symm)) (execute steps ((execute steps).symm x))
    = (execute steps).symm x := by
      have e := execute_mirror steps
      rw [mirror, execute_append] at e
      exact congrArg (fun p : Equiv.Perm α => p ((execute steps).symm x)) e
  simpa using cancel

theorem execute_block (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) :
    execute (block input next output k) =
      let U := execute (compute input next k)
      U.trans ((mark output).trans U.symm) := by
  simp only [block, execute_append, execute_reverse, execute, Equiv.trans_refl, Equiv.trans_assoc]

@[simp] theorem mark_symm (output : Word w → Bool) :
    (mark (n := n) (k := k) output).symm = mark output := rfl

theorem execute_block_symm (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) :
    (execute (block input next output k)).symm = execute (block input next output k) := by
  rw [execute_block]
  rfl

def cleanPayload (x : Word n) (bit : Bool) : Payload n w k :=
  (x, fun _ => zeroWord w, bit)

theorem compute_clean_bit (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (x : Word n) (bit : Bool) :
    output ((execute (compute input next k) (cleanPayload x bit)).2.1 (outputSlot k)) =
      result input next output k x := by
  have slots := slots_nodup k
  have hInOut : inputSlot k ≠ outputSlot k := by
    intro equal
    exact (List.nodup_cons.mp slots).1 (by simp [equal])
  have clean : Clean ((load (k := k) input (cleanPayload x bit)).2.1) (scratchSlots k) := by
    intro i hi
    have ne : i ≠ inputSlot k := by
      rintro rfl
      exact (List.nodup_cons.mp slots).1 (List.mem_cons_of_mem _ hi)
    change Function.update (fun _ => zeroWord w) (inputSlot k) _ i = zeroWord w
    simp [Function.update_of_ne ne]
  rw [execute_compute, run_program_clean _ _ _ clean]
  change output (addTo (next^[2 ^ k]) (inputSlot k) (outputSlot k) _ (outputSlot k)) = _
  rw [addTo_apply_dst]
  let R := Function.update (fun _ => zeroWord w) (inputSlot k) (wordXor (zeroWord w) (input x))
  change output (wordXor (R (outputSlot k)) ((next^[2 ^ k]) (R (inputSlot k)))) =
    result input next output k x
  simp [R, Function.update_of_ne hInOut.symm, result]

theorem execute_clean_block (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (x : Word n) (bit : Bool) :
    execute (block input next output k) (cleanPayload x bit) =
      cleanPayload x (bit ^^ result input next output k x) := by
  let U := execute (compute input next k)
  rw [execute_block]
  change U.symm (mark output (U (cleanPayload x bit))) = _
  apply U.injective
  rw [Equiv.apply_symm_apply]
  have value := compute_clean_bit (k := k) input next output x bit
  rw [execute_compute] at value
  simp only [U, execute_compute, cleanPayload] at value ⊢
  change (x, run next (program k) ((load input (cleanPayload x bit)).2.1),
    bit ^^ _) = (x, run next (program k)
      ((load input (cleanPayload x (bit ^^ result input next output k x))).2.1), _)
  rw [value]
  rfl

abbrev StateWidth (n w k : ℕ) := n + ((k + 2) * w + 1)

def coordinates (n w k : ℕ) :
    (Fin n ⊕ ((Fin (k + 2) × Fin w) ⊕ Fin 1)) ≃ Fin (StateWidth n w k) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv)).trans finSumFinEquiv

def flagPort (n w k : ℕ) : Fin (StateWidth n w k) :=
  coordinates n w k (Sum.inr (Sum.inr 0))

def layout (n w k : ℕ) : Payload n w k ≃ LayeredWord (StateWidth n w k) where
  toFun p j := match (coordinates n w k).symm j with
    | Sum.inl i => p.1 i
    | Sum.inr (Sum.inl (r, i)) => p.2.1 r i
    | Sum.inr (Sum.inr _) => p.2.2
  invFun word :=
    (fun i => word (coordinates n w k (Sum.inl i)),
      fun r i => word (coordinates n w k (Sum.inr (Sum.inl (r, i)))),
      word (flagPort n w k))
  left_inv p := by
    rcases p with ⟨x, R, bit⟩
    simp [flagPort]
  right_inv word := by
    funext j
    obtain ⟨port, rfl⟩ := (coordinates n w k).surjective j
    simp only [Equiv.symm_apply_apply]
    rcases port with i | port
    · rfl
    rcases port with ⟨r, i⟩ | i
    · rfl
    have atZero : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def cleanPorts (n w k : ℕ) : Fin (StateWidth n w k) → Fin n ⊕ Bool :=
  Sum.elim Sum.inl (fun _ => Sum.inr false) ∘ (coordinates n w k).symm

theorem pinnedClean (x : Word n) :
    pinnedCutState (cleanPorts n w k) x = layout n w k (cleanPayload x false) := by
  funext j
  change Sum.elim x (fun b => b) (cleanPorts n w k j) = _
  simp only [cleanPorts, Function.comp_apply]
  change _ = match (coordinates n w k).symm j with
    | Sum.inl i => x i
    | Sum.inr (Sum.inl (r, i)) => (zeroWord w) i
    | Sum.inr (Sum.inr _) => false
  rcases (coordinates n w k).symm j with i | (⟨r, i⟩ | q) <;> rfl

theorem execute_map_layout (steps : List (Equiv.Perm (Payload n w k))) :
    execute (steps.map (layout n w k).permCongr) = (layout n w k).permCongr (execute steps) := by
  induction steps with
  | nil => simp [execute]
  | cons p rest ih => simp [execute, ih, Equiv.permCongr_trans]

def wordBlock (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) : List (Equiv.Perm (LayeredWord (StateWidth n w k))) :=
  (block input next output k).map (layout n w k).permCongr

theorem wordBlock_length (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) :
    (wordBlock input next output k).length = 2 * 3 ^ k + 3 := by
  simp [wordBlock, block, compute]
  omega

abbrev Horizon {n w : ℕ} (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) : ℕ :=
  (mirror (wordBlock input next output k)).length

noncomputable def computationGraph (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) : LayeredCutGraph (StateWidth n w k) (Horizon input next output k) :=
  mirroredGraph (wordBlock input next output k) (fun state => state (flagPort n w k))

theorem computationGraph_unique_cut (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) :
    ∃! c, LayeredGraphCut (computationGraph input next output k) c :=
  mirroredGraph_unique_cut _ _

theorem midpoint_forces_result (input : Word n → Word w) (next : Word w → Word w)
    (output : Word w → Bool) (k : ℕ) {c : _}
    (cut : LayeredGraphCut (computationGraph input next output k) c) (x : Word n) :
    c (midpoint (wordBlock input next output k)) (pinnedCutState (cleanPorts n w k) x) =
      result input next output k x := by
  rw [pinnedClean, mirroredGraph_midpoint_forced _ _ cut, wordBlock, execute_map_layout]
  change layout n w k ((execute (block input next output k)).symm
    ((layout n w k).symm (layout n w k (cleanPayload x false)))) (flagPort n w k) = _
  rw [Equiv.symm_apply_apply, execute_block_symm, execute_clean_block]
  change ((layout n w k).symm
    (layout n w k (cleanPayload x (false ^^ result input next output k x)))).2.2 = _
  rw [Equiv.symm_apply_apply]
  exact Bool.false_xor _

/-- Any circuit for the indexed cut of the mirror also computes the original
iterated output, with only two shared constants added to its gate budget. -/
theorem cb_result_of_indexed_cut {h g : ℕ} (input : Word n → Word w)
    (next : Word w → Word w) (output : Word w → Bool) (k : ℕ)
    {code : Fin (Horizon input next output k + 1) → LayeredWord h}
    {F : ((Fin h ⊕ Fin (StateWidth n w k)) → Bool) → Bool}
    (cut : IndexedCutCircuit (computationGraph input next output k) code g F) :
    Cb (Fin n) (g + 2) (result input next output k) :=
  cut.cb_of_forced_checkpoint (midpoint (wordBlock input next output k))
    (cleanPorts n w k) fun _ valid => midpoint_forces_result input next output k valid

end PEqualNP.ResolutionCover.SliceComparator.ReversibleComputationCut
