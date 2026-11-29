import Mathlib

namespace PEqualNP.SignedTropical

/-- The operands of a gate refer only to earlier positions. -/
inductive Gate (v j : ℕ) where
  | input (i : Fin v)
  | constant (c : ℝ)
  | maximum (l r : Fin j)
  | add (l r : Fin j)
  | scale (c : ℝ) (positive : 0 < c) (z : Fin j)

structure Circuit (v s : ℕ) where
  gates : (g : Fin s) → Gate v g.val
  output : Fin s

variable {v s : ℕ}

def child (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val,i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

noncomputable def eval (C : Circuit v s) (w : Fin v → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .constant c => c
  | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
  | .add l r => eval C w (child g l) + eval C w (child g r)
  | .scale c _ z => c * eval C w (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_step (C : Circuit v s) (w : Fin v → ℝ) (g : Fin s) :
    eval C w g = match C.gates g with
      | .input i => w i
      | .constant c => c
      | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
      | .add l r => eval C w (child g l) + eval C w (child g r)
      | .scale c _ z => c * eval C w (child g z) := by
  rw [eval]

noncomputable def binary (x : Fin v → Bool) : Fin v → ℝ :=
  fun i => if x i then 1 else 0

theorem binary_le_one (x : Fin v → Bool) (i : Fin v) : binary x i ≤ 1 := by
  cases h : x i <;> norm_num [binary,h]

def Circuit.Top (C : Circuit v s) (x : Fin v → Bool) (g : Fin s) : Prop :=
  eval C (binary x) g = eval C (fun _ => 1) g

def Circuit.isMaximum (C : Circuit v s) (g : Fin s) : Bool :=
  match C.gates g with
  | .maximum _ _ => true
  | _ => false

def Circuit.maximumGates (C : Circuit v s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => C.isMaximum g = true)

def Circuit.maxCount (C : Circuit v s) : ℕ := C.maximumGates.card

@[simp] theorem Circuit.mem_maximumGates (C : Circuit v s) (g : Fin s) :
    g ∈ C.maximumGates ↔ C.isMaximum g = true := by
  simp [Circuit.maximumGates]

/-- Positive scaling and the binary operations preserve the coordinatewise order. -/
theorem eval_mono (C : Circuit v s) {w w' : Fin v → ℝ}
    (h : ∀ i, w i ≤ w' i) (g : Fin s) : eval C w g ≤ eval C w' g := by
  rw [eval_step C w g,eval_step C w' g]
  cases C.gates g with
  | input i => exact h i
  | constant _ => exact le_rfl
  | maximum l r => exact max_le_max (eval_mono C h (child g l)) (eval_mono C h (child g r))
  | add l r => exact add_le_add (eval_mono C h (child g l)) (eval_mono C h (child g r))
  | scale c positive z => exact mul_le_mul_of_nonneg_left (eval_mono C h (child g z)) positive.le
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem max_eq_top_iff {a b A B : ℝ} (left : a ≤ A) (right : b ≤ B) :
    max a b = max A B ↔
      (A = max A B ∧ a = A) ∨ (B = max A B ∧ b = B) := by
  constructor
  · intro eq
    rcases le_total a b with less | less
    · have best : b = max A B := (max_eq_right less).symm.trans eq
      have tie : B = max A B := le_antisymm (le_max_right _ _) (best ▸ right)
      exact Or.inr ⟨tie,best.trans tie.symm⟩
    · have best : a = max A B := (max_eq_left less).symm.trans eq
      have tie : A = max A B := le_antisymm (le_max_left _ _) (best ▸ left)
      exact Or.inl ⟨tie,best.trans tie.symm⟩
  · rintro (⟨tie,eq⟩ | ⟨tie,eq⟩)
    · exact le_antisymm (max_le_max left right)
        ((tie.symm.trans eq.symm).le.trans (le_max_left _ _))
    · exact le_antisymm (max_le_max left right)
        ((tie.symm.trans eq.symm).le.trans (le_max_right _ _))

/-- Local rules for reaching a gate's value at the all-ones input. -/
theorem top_iff (C : Circuit v s) (x : Fin v → Bool) (g : Fin s) :
    C.Top x g ↔ match C.gates g with
      | .input i => x i = true
      | .constant _ => True
      | .maximum l r =>
          (eval C (fun _ => 1) (child g l) = eval C (fun _ => 1) g ∧ C.Top x (child g l)) ∨
          (eval C (fun _ => 1) (child g r) = eval C (fun _ => 1) g ∧ C.Top x (child g r))
      | .add l r => C.Top x (child g l) ∧ C.Top x (child g r)
      | .scale _ _ z => C.Top x (child g z) := by
  have bound (p : Fin s) : eval C (binary x) p ≤ eval C (fun _ => 1) p :=
    eval_mono C (binary_le_one x) p
  unfold Circuit.Top
  rw [eval_step C (binary x) g,eval_step C (fun _ => 1) g]
  cases C.gates g with
  | input i => cases h : x i <;> norm_num [binary,h]
  | constant _ => simp
  | maximum l r => exact max_eq_top_iff (bound (child g l)) (bound (child g r))
  | add l r =>
    have left := bound (child g l)
    have right := bound (child g r)
    constructor
    · intro eq
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨eqL,eqR⟩
      exact congrArg₂ (· + ·) eqL eqR
  | scale c positive z =>
    exact ⟨mul_left_cancel₀ positive.ne',fun eq => congrArg (c * ·) eq⟩

end PEqualNP.SignedTropical
