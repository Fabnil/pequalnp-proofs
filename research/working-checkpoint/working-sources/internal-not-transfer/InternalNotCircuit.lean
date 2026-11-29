import BudgetedComplementMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- A monotone affine circuit may also complement an earlier wire. -/
inductive Gate (V : Type) (j : ℕ) where
  | mono (op : AffineMonotone.Gate V j)
  | neg (a : Fin j)

structure Circuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

abbrev child (g : Fin s) (a : Fin g.val) : Fin s := AffineMonotone.child g a

theorem child_lt (g : Fin s) (a : Fin g.val) : child g a < g := AffineMonotone.child_lt g a

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.input i) => w i
  | .mono (.affine bias weight _) => bias + ∑ p : Fin g.val, weight p * eval C w (child g p)
  | .mono (.nonlinear f _ l r) => f (eval C w (child g l), eval C w (child g r))
  | .neg a => 1 - eval C w (child g a)
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

def Circuit.isNot (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .neg _ => true
  | .mono _ => false

def Circuit.notGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => C.isNot g = true

@[simp] theorem Circuit.mem_notGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.notGates ↔ C.isNot g = true := by
  simp [Circuit.notGates]

theorem Circuit.mem_notGates_iff (C : Circuit V s) (g : Fin s) :
    g ∈ C.notGates ↔ ∃ a, C.gates g = .neg a := by
  cases gate : C.gates g <;> simp [Circuit.isNot, gate]

def Circuit.isNonlinear (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .mono (.nonlinear _ _ _ _) => true
  | _ => false

def Circuit.nonlinearGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => C.isNonlinear g = true

@[simp] theorem Circuit.mem_nonlinearGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.nonlinearGates ↔ C.isNonlinear g = true := by
  simp [Circuit.nonlinearGates]

/-- Fix each complement's output by replacing that gate with a constant. -/
noncomputable def Circuit.pin (C : Circuit V s) (pins : Fin s → ℝ) : AffineMonotone.Circuit V s where
  gates g := match C.gates g with
    | .mono op => op
    | .neg _ => .constant (pins g)
  output := C.output

@[simp] theorem pin_output (C : Circuit V s) (pins : Fin s → ℝ) : (C.pin pins).output = C.output := rfl

@[simp] theorem pin_nonlinearGates (C : Circuit V s) (pins : Fin s → ℝ) :
    (C.pin pins).nonlinearGates = C.nonlinearGates := by
  ext g
  cases gate : C.gates g with
  | mono op =>
    cases op <;> simp [Circuit.pin, Circuit.isNonlinear, AffineMonotone.Circuit.isNonlinear, gate]
  | neg a =>
    simp [Circuit.pin, Circuit.isNonlinear, AffineMonotone.Circuit.isNonlinear,
      AffineMonotone.Gate.constant, gate]

theorem eval_pin_of_prefix (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ) (g : Fin s)
    (agree : ∀ j, j ≤ g → j ∈ C.notGates → eval C w j = pins j) :
    AffineMonotone.eval (C.pin pins) w g = eval C w g := by
  cases gate : C.gates g with
  | mono op =>
    have pinned : (C.pin pins).gates g = op := by simp [Circuit.pin, gate]
    have agreesEarlier (a : Fin g.val) (j : Fin s) (hj : j ≤ child g a) (member : j ∈ C.notGates) :
        eval C w j = pins j :=
      agree j (hj.trans (child_lt g a).le) member
    rw [AffineMonotone.eval, pinned, eval, gate]
    cases op with
    | input i => rfl
    | affine bias weight nonneg =>
      change bias + (∑ a : Fin g.val, weight a * AffineMonotone.eval (C.pin pins) w (child g a)) =
        bias + ∑ a : Fin g.val, weight a * eval C w (child g a)
      apply congrArg (fun total : ℝ => bias + total)
      apply Finset.sum_congr rfl
      intro a _
      rw [eval_pin_of_prefix C pins w (child g a) (agreesEarlier a)]
    | nonlinear f mono l r =>
      change f (AffineMonotone.eval (C.pin pins) w (child g l),
        AffineMonotone.eval (C.pin pins) w (child g r)) = f (eval C w (child g l), eval C w (child g r))
      rw [eval_pin_of_prefix C pins w (child g l) (agreesEarlier l),
        eval_pin_of_prefix C pins w (child g r) (agreesEarlier r)]
  | neg a =>
    have pinned : (C.pin pins).gates g = .constant (pins g) := by simp [Circuit.pin, gate]
    rw [AffineMonotone.eval_constant (C.pin pins) w g (pins g) pinned]
    exact (agree g le_rfl ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)).symm
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_pin (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ)
    (agree : ∀ j ∈ C.notGates, eval C w j = pins j) (g : Fin s) :
    AffineMonotone.eval (C.pin pins) w g = eval C w g :=
  eval_pin_of_prefix C pins w g (fun j _ => agree j)

theorem eval_le_of_nots_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z) (g : Fin s)
    (agree : ∀ j, j ≤ g → j ∈ C.notGates → eval C w j = eval C z j) : eval C w g ≤ eval C z g := by
  cases gate : C.gates g with
  | mono op =>
    have agreesEarlier (a : Fin g.val) (j : Fin s) (hj : j ≤ child g a) (member : j ∈ C.notGates) :
        eval C w j = eval C z j :=
      agree j (hj.trans (child_lt g a).le) member
    conv_lhs => rw [eval, gate]
    conv_rhs => rw [eval, gate]
    cases op with
    | input i => exact ordered i
    | affine bias weight nonneg =>
      exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (eval_le_of_nots_eq C w z ordered (child g a) (agreesEarlier a)) (nonneg a))
    | nonlinear f mono l r =>
      exact mono ⟨eval_le_of_nots_eq C w z ordered (child g l) (agreesEarlier l),
        eval_le_of_nots_eq C w z ordered (child g r) (agreesEarlier r)⟩
  | neg a => exact (agree g le_rfl ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)).le
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_not_antitone_of_earlier_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z)
    (g : Fin s) (neg : g ∈ C.notGates)
    (earlier : ∀ j, j < g → j ∈ C.notGates → eval C w j = eval C z j) : eval C z g ≤ eval C w g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp neg
  have operand := eval_le_of_nots_eq C w z ordered (child g a)
    (fun j before member => earlier j (lt_of_le_of_lt before (child_lt g a)) member)
  conv_lhs => rw [eval, gate]
  conv_rhs => rw [eval, gate]
  exact sub_le_sub_left operand 1

def BinaryInput (w : V → ℝ) : Prop := ∀ i, w i = 0 ∨ w i = 1

/-- Complement wires remain Boolean on binary inputs, even if other wires are real. -/
def Circuit.BooleanNots (C : Circuit V s) : Prop :=
  ∀ w, BinaryInput w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1

end PEqualNP.ResolutionCover.InternalNot
