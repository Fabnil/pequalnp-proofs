import MinPlusCircuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace PEqualNP.ResolutionCover.MinPlus

variable {V : Type} {s : ℕ}

/-- At an input, count one if its coordinate can increase. Addition adds the
two counts and minimum uses the larger count. -/
def Circuit.inputLoad (C : Circuit V s) (modified : V → Bool) (g : Fin s) : ℕ :=
  match C.gates g with
  | .input v => if modified v then 1 else 0
  | .constant _ => 0
  | .minimum l r => max (C.inputLoad modified (child g l)) (C.inputLoad modified (child g r))
  | .add l r => C.inputLoad modified (child g l) + C.inputLoad modified (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- A unit increase on modified input coordinates changes each gate's value
upwards by at most its input load. The bounds need only hold at input gates. -/
theorem Circuit.eval_le_eval_add_inputLoad_of_input_bounds (C : Circuit V s)
    (modified : V → Bool) {x y : V → ℝ}
    (bounds : ∀ (g : Fin s) (v : V), C.gates g = .input v →
      x v ≤ y v + (if modified v then 1 else 0)) (g : Fin s) :
    C.eval x g ≤ C.eval y g + (C.inputLoad modified g : ℝ) := by
  have earlier (a : Fin g.val) := C.eval_le_eval_add_inputLoad_of_input_bounds modified bounds (child g a)
  rw [Circuit.eval.eq_def C x g, Circuit.eval.eq_def C y g, Circuit.inputLoad.eq_def C modified g]
  cases source : C.gates g with
  | input v =>
    cases changed : modified v <;> simpa [changed] using bounds g v source
  | constant c => simp
  | minimum l r =>
    change min (C.eval x (child g l)) (C.eval x (child g r)) ≤
      min (C.eval y (child g l)) (C.eval y (child g r)) +
        ((max (C.inputLoad modified (child g l)) (C.inputLoad modified (child g r)) : ℕ) : ℝ)
    rcases le_total (C.eval y (child g l)) (C.eval y (child g r)) with left | right
    · rw [min_eq_left left]
      exact (min_le_left _ _).trans ((earlier l).trans
        (add_le_add le_rfl (Nat.cast_le.mpr (le_max_left _ _))))
    · rw [min_eq_right right]
      exact (min_le_right _ _).trans ((earlier r).trans
        (add_le_add le_rfl (Nat.cast_le.mpr (le_max_right _ _))))
  | add l r =>
    change C.eval x (child g l) + C.eval x (child g r) ≤
      C.eval y (child g l) + C.eval y (child g r) +
        ((C.inputLoad modified (child g l) + C.inputLoad modified (child g r) : ℕ) : ℝ)
    rw [Nat.cast_add, add_add_add_comm]
    exact add_le_add (earlier l) (earlier r)
termination_by g.val
decreasing_by exact child_lt _ _

theorem Circuit.eval_le_eval_add_inputLoad (C : Circuit V s) (modified : V → Bool)
    {x y : V → ℝ} (bounds : ∀ v, x v ≤ y v + (if modified v then 1 else 0)) (g : Fin s) :
    C.eval x g ≤ C.eval y g + (C.inputLoad modified g : ℝ) :=
  C.eval_le_eval_add_inputLoad_of_input_bounds modified (fun _ v _ => bounds v) g

/-- If every input gate reads an unmodified coordinate, the load vanishes everywhere. -/
theorem Circuit.inputLoad_eq_zero_of_no_input (C : Circuit V s) (modified : V → Bool)
    (off : ∀ (g : Fin s) (v : V), C.gates g = .input v → modified v = false) (g : Fin s) :
    C.inputLoad modified g = 0 := by
  have earlier (a : Fin g.val) := C.inputLoad_eq_zero_of_no_input modified off (child g a)
  rw [Circuit.inputLoad.eq_def C modified g]
  cases source : C.gates g with
  | input v => simp [off g v source]
  | constant c => rfl
  | minimum l r => simp [earlier l, earlier r]
  | add l r => simp [earlier l, earlier r]
termination_by g.val
decreasing_by exact child_lt _ _

theorem Circuit.eval_le_of_le_named_inputs (C : Circuit V s) {x y : V → ℝ}
    (ordered : ∀ (g : Fin s) (v : V), C.gates g = .input v → x v ≤ y v) (g : Fin s) :
    C.eval x g ≤ C.eval y g := by
  have bounds (j : Fin s) (v : V) (named : C.gates j = .input v) :
      x v ≤ y v + (if (false : Bool) then 1 else 0) := by simpa using ordered j v named
  have load := C.inputLoad_eq_zero_of_no_input (fun _ => false) (fun _ _ _ => rfl) g
  have changeBound := C.eval_le_eval_add_inputLoad_of_input_bounds (fun _ => false) bounds g
  simpa only [load, Nat.cast_zero, add_zero] using changeBound

theorem Circuit.eval_mono (C : Circuit V s) {x y : V → ℝ}
    (ordered : ∀ v, x v ≤ y v) (g : Fin s) : C.eval x g ≤ C.eval y g :=
  C.eval_le_of_le_named_inputs (fun _ v _ => ordered v) g

private def Gate.inputRows {j : ℕ} : Gate V j → Finset V
  | .input v => {v}
  | _ => ∅

private theorem mem_gate_inputRows {j : ℕ} (g : Gate V j) (v : V) :
    v ∈ g.inputRows ↔ g = .input v := by
  cases g <;> simp [Gate.inputRows, eq_comm]

variable [DecidableEq V]

/-- Distinct coordinates named by input gates anywhere in the circuit. -/
def Circuit.inputRows (C : Circuit V s) : Finset V :=
  Finset.univ.biUnion fun g : Fin s => (C.gates g).inputRows

theorem Circuit.mem_inputRows (C : Circuit V s) (v : V) :
    v ∈ C.inputRows ↔ ∃ g : Fin s, C.gates g = .input v := by
  simp only [Circuit.inputRows, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_gate_inputRows]

theorem Circuit.inputRows_card_le (C : Circuit V s) : C.inputRows.card ≤ s := by
  calc
    _ ≤ (Finset.univ : Finset (Fin s)).card * 1 := by
      apply Finset.card_biUnion_le_card_mul
      intro g _
      cases C.gates g <;> simp [Gate.inputRows]
    _ = s := by simp

theorem Circuit.inputLoad_eq_zero_of_disjoint (C : Circuit V s) (M : Finset V)
    (apart : Disjoint M C.inputRows) (g : Fin s) :
    C.inputLoad (fun v => decide (v ∈ M)) g = 0 := by
  apply C.inputLoad_eq_zero_of_no_input
  intro j v named
  exact decide_eq_false (fun hit => Finset.disjoint_left.mp apart hit ((C.mem_inputRows v).mpr ⟨j,named⟩))

/-- Agreement on the named coordinates gives agreement at every gate. -/
theorem Circuit.eval_eq_of_inputs_eq (C : Circuit V s) (x y : V → ℝ)
    (same : ∀ v ∈ C.inputRows, x v = y v) (g : Fin s) : C.eval x g = C.eval y g := by
  have agreement (j : Fin s) (v : V) (named : C.gates j = .input v) : x v = y v :=
    same v ((C.mem_inputRows v).mpr ⟨j,named⟩)
  exact (C.eval_le_of_le_named_inputs (fun j v named => (agreement j v named).le) g).antisymm
    (C.eval_le_of_le_named_inputs (fun j v named => (agreement j v named).ge) g)

end PEqualNP.ResolutionCover.MinPlus
