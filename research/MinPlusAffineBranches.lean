import MinPlusInputLoad
import MinPlusScaledEvaluation
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.ResolutionCover.MinPlus

open scoped BigOperators

variable {V : Type} {s : ℕ}

def Circuit.isMinimum (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .minimum _ _ => true
  | _ => false

def Circuit.minimumGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => C.isMinimum g = true

def Circuit.minimumCount (C : Circuit V s) : ℕ := C.minimumGates.card

@[simp] theorem Circuit.mem_minimumGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.minimumGates ↔ C.isMinimum g = true := by
  simp [Circuit.minimumGates]

/-- A single choice at each minimum, used by every consumer of that gate. -/
abbrev Branch (C : Circuit V s) := ↥C.minimumGates → Bool

theorem card_branch (C : Circuit V s) : Fintype.card (Branch C) = 2^C.minimumCount := by
  simp only [Branch, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Circuit.minimumCount]

/-- Affine functions with a natural constant and natural coefficients. -/
structure AffineForm (V : Type) where
  bias : ℕ
  coeff : V → ℕ

noncomputable def AffineForm.eval [Fintype V] (A : AffineForm V) (w : V → ℝ) : ℝ :=
  (A.bias : ℝ) + ∑ v, (A.coeff v : ℝ) * w v

/-- Evaluate a branch after scaling the constants of the min-plus circuit. -/
noncomputable def AffineForm.evalScaled [Fintype V] (A : AffineForm V) (scale : ℕ)
    (w : V → ℝ) : ℝ :=
  ((scale*A.bias : ℕ) : ℝ) + ∑ v, (A.coeff v : ℝ) * w v

@[simp] theorem AffineForm.evalScaled_one [Fintype V] (A : AffineForm V) (w : V → ℝ) :
    A.evalScaled 1 w = A.eval w := by simp [AffineForm.evalScaled, AffineForm.eval]

private noncomputable def AffineForm.input (v : V) : AffineForm V := by
  classical
  exact ⟨0, fun u => if v = u then 1 else 0⟩

private def AffineForm.constant (a : ℕ) : AffineForm V := ⟨a, fun _ => 0⟩

private def AffineForm.add (A B : AffineForm V) : AffineForm V :=
  ⟨A.bias+B.bias, fun v => A.coeff v + B.coeff v⟩

private theorem AffineForm.evalScaled_input [Fintype V] (v : V) (scale : ℕ) (w : V → ℝ) :
    (AffineForm.input v).evalScaled scale w = w v := by
  classical
  unfold AffineForm.evalScaled AffineForm.input
  simp only [Nat.mul_zero, Nat.cast_zero, zero_add]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ different
    simp [Ne.symm different]
  · simp

private theorem AffineForm.evalScaled_constant [Fintype V] (a scale : ℕ) (w : V → ℝ) :
    (AffineForm.constant a).evalScaled scale w = ((scale*a : ℕ) : ℝ) := by
  simp [AffineForm.evalScaled, AffineForm.constant]

private theorem AffineForm.evalScaled_add [Fintype V] (A B : AffineForm V) (scale : ℕ) (w : V → ℝ) :
    (A.add B).evalScaled scale w = A.evalScaled scale w + B.evalScaled scale w := by
  simp only [AffineForm.evalScaled, AffineForm.add, Nat.mul_add, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

private def branchBit (C : Circuit V s) (b : Branch C) (g : Fin s) : Bool :=
  if mem : g ∈ C.minimumGates then b ⟨g,mem⟩ else false

/-- Freeze each minimum to its selected operand and compute the resulting
affine form. A true choice selects the left operand. -/
noncomputable def Circuit.branchForm (C : Circuit V s) (b : Branch C) (g : Fin s) : AffineForm V :=
  match C.gates g with
  | .input v => AffineForm.input v
  | .constant a => AffineForm.constant a
  | .minimum l r => if branchBit C b g then C.branchForm b (child g l) else C.branchForm b (child g r)
  | .add l r => (C.branchForm b (child g l)).add (C.branchForm b (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Freezing minima can only increase the value, even on signed real inputs. -/
theorem Circuit.evalScaled_le_branchForm [Fintype V] (C : Circuit V s) (b : Branch C)
    (scale : ℕ) (w : V → ℝ) (g : Fin s) : C.evalScaled scale w g ≤ (C.branchForm b g).evalScaled scale w := by
  have earlier (a : Fin g.val) := C.evalScaled_le_branchForm b scale w (child g a)
  rw [Circuit.evalScaled_eq_def C scale w g, Circuit.branchForm.eq_def C b g]
  cases gate : C.gates g with
  | input v => simp [AffineForm.evalScaled_input]
  | constant a => simp [AffineForm.evalScaled_constant]
  | minimum l r =>
    cases chosen : branchBit C b g
    · simpa [chosen] using
        (min_le_right (C.evalScaled scale w (child g l)) (C.evalScaled scale w (child g r))).trans (earlier r)
    · simpa [chosen] using
        (min_le_left (C.evalScaled scale w (child g l)) (C.evalScaled scale w (child g r))).trans (earlier l)
  | add l r =>
    simp only [AffineForm.evalScaled_add]
    exact add_le_add (earlier l) (earlier r)
termination_by g.val
decreasing_by exact child_lt _ _

theorem Circuit.eval_le_branchForm [Fintype V] (C : Circuit V s) (b : Branch C)
    (w : V → ℝ) (g : Fin s) : C.eval w g ≤ (C.branchForm b g).eval w := by
  simpa only [Circuit.evalScaled_one, AffineForm.evalScaled_one] using C.evalScaled_le_branchForm b 1 w g

private noncomputable def minimizingBranch (C : Circuit V s) (scale : ℕ) (w : V → ℝ) : Branch C :=
  fun g => match C.gates g.val with
    | .minimum l r => decide (C.evalScaled scale w (child g.val l) ≤ C.evalScaled scale w (child g.val r))
    | _ => false

private theorem minimizingBranch_attains [Fintype V] (C : Circuit V s) (scale : ℕ)
    (w : V → ℝ) (g : Fin s) :
    (C.branchForm (minimizingBranch C scale w) g).evalScaled scale w = C.evalScaled scale w g := by
  have earlier (a : Fin g.val) := minimizingBranch_attains C scale w (child g a)
  rw [Circuit.branchForm.eq_def C (minimizingBranch C scale w) g, Circuit.evalScaled_eq_def C scale w g]
  cases gate : C.gates g with
  | input v => exact AffineForm.evalScaled_input v scale w
  | constant a => exact AffineForm.evalScaled_constant a scale w
  | minimum l r =>
    have mem : g ∈ C.minimumGates := (C.mem_minimumGates g).mpr (by simp [Circuit.isMinimum, gate])
    have choice : branchBit C (minimizingBranch C scale w) g =
        decide (C.evalScaled scale w (child g l) ≤ C.evalScaled scale w (child g r)) := by
      simp [branchBit, mem, minimizingBranch, gate]
    by_cases left : C.evalScaled scale w (child g l) ≤ C.evalScaled scale w (child g r)
    · simpa [choice, left, min_eq_left left] using earlier l
    · have right : C.evalScaled scale w (child g r) ≤ C.evalScaled scale w (child g l) := le_of_not_ge left
      simpa [choice, left, min_eq_right right] using earlier r
  | add l r => simp only [AffineForm.evalScaled_add, earlier l, earlier r]
termination_by g.val
decreasing_by exact child_lt _ _

/-- Scaling all constants preserves the branch representation with the same
coefficients and a scaled affine bias. -/
theorem Circuit.exists_attaining_scaled_branch [Fintype V] (C : Circuit V s) (scale : ℕ) (w : V → ℝ) :
    ∃ b : Branch C, ∀ g, (C.branchForm b g).evalScaled scale w = C.evalScaled scale w g :=
  ⟨minimizingBranch C scale w, minimizingBranch_attains C scale w⟩

/-- One branch attains the circuit value at all gates simultaneously for this input. -/
theorem Circuit.exists_attaining_branch [Fintype V] (C : Circuit V s) (w : V → ℝ) :
    ∃ b : Branch C, ∀ g, (C.branchForm b g).eval w = C.eval w g := by
  simpa only [Circuit.evalScaled_one, AffineForm.evalScaled_one] using C.exists_attaining_scaled_branch 1 w

/-- A branch coefficient is bounded by the circuit's load on that coordinate. -/
theorem Circuit.branchCoeff_le_inputLoad [DecidableEq V] (C : Circuit V s) (b : Branch C)
    (v : V) (g : Fin s) :
    (C.branchForm b g).coeff v ≤ C.inputLoad (fun t => decide (t=v)) g := by
  have earlier (a : Fin g.val) := C.branchCoeff_le_inputLoad b v (child g a)
  rw [Circuit.branchForm.eq_def C b g, Circuit.inputLoad.eq_def C (fun t => decide (t=v)) g]
  cases gate : C.gates g with
  | input u => by_cases same : u=v <;> simp [AffineForm.input, same]
  | constant a => exact Nat.le_refl _
  | minimum l r =>
    cases chosen : branchBit C b g
    · simpa [chosen] using (earlier r).trans (le_max_right (C.inputLoad _ (child g l)) _)
    · simpa [chosen] using (earlier l).trans (le_max_left _ (C.inputLoad _ (child g r)))
  | add l r => exact Nat.add_le_add (earlier l) (earlier r)
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.MinPlus
