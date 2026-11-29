import SparsePartiteBinaryMatching

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Affine gates may use every earlier wire with nonnegative coefficients. A nonlinear
gate applies a monotone function to two earlier wire values. -/
inductive Gate (V : Type) (j : Nat) where
  | input (i : V)
  | affine (bias : ℝ) (weight : Fin j → ℝ) (nonneg : ∀ p, 0 ≤ weight p)
  | nonlinear (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin j)

structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

def child (g : Fin s) (i : Fin g.val) : Fin s := ⟨i.val, i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .affine bias weight _ => bias + ∑ p : Fin g.val, weight p * eval C w (child g p)
  | .nonlinear f _ l r => f (eval C w (child g l), eval C w (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def Circuit.isNonlinear (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .nonlinear _ _ _ _ => true
  | _ => false

def Circuit.nonlinearGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => C.isNonlinear g = true)

@[simp] theorem Circuit.mem_nonlinearGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.nonlinearGates ↔ C.isNonlinear g = true := by
  simp [Circuit.nonlinearGates]

/-- The coordinates available after cutting the circuit at its nonlinear gates. -/
abbrev CutInputs (C : Circuit V s) := V ⊕ ↥C.nonlinearGates

private noncomputable def basisCoeff {U : Type} (u j : U) : ℝ := by
  classical
  exact if j = u then 1 else 0

noncomputable def cutBias (C : Circuit V s) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input _ | .nonlinear _ _ _ _ => 0
  | .affine bias weight _ => bias + ∑ p : Fin g.val, weight p * cutBias C (child g p)
termination_by g.val
decreasing_by exact child_lt _ _

noncomputable def cutCoeff (C : Circuit V s) (g : Fin s) : CutInputs C → ℝ :=
  match C.gates g with
  | .input i => basisCoeff (.inl i)
  | .affine _ weight _ => fun u => ∑ p : Fin g.val, weight p * cutCoeff C (child g p) u
  | .nonlinear _ _ _ _ => fun u => match u with
    | .inl _ => 0
    | .inr m => if m.val = g then 1 else 0
termination_by g.val
decreasing_by exact child_lt _ _

theorem cutCoeff_nonneg (C : Circuit V s) (g : Fin s) (u : CutInputs C) :
    0 ≤ cutCoeff C g u := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 ≤ basisCoeff (.inl i) u
    unfold basisCoeff
    split <;> norm_num
  | affine bias weight nonneg =>
    exact Finset.sum_nonneg fun p _ => mul_nonneg (nonneg p) (cutCoeff_nonneg C (child g p) u)
  | nonlinear f mono l r =>
    cases u with
    | inl i => exact le_rfl
    | inr m =>
      change 0 ≤ (if m.val = g then (1 : ℝ) else 0)
      split <;> norm_num
termination_by g.val
decreasing_by exact child_lt _ _

theorem cutCoeff_zero_of_later (C : Circuit V s) (g : Fin s) (m : ↥C.nonlinearGates)
    (later : g.val < m.val.val) : cutCoeff C g (.inr m) = 0 := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i => simp [basisCoeff]
  | affine bias weight nonneg =>
    change (∑ p : Fin g.val, weight p * cutCoeff C (child g p) (.inr m)) = 0
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [cutCoeff_zero_of_later C (child g p) m ((child_lt g p).trans later), mul_zero]
  | nonlinear f mono l r =>
    have different : m.val ≠ g := fun eq => lt_irrefl _ (by simpa only [eq] using later)
    change (if m.val = g then (1 : ℝ) else 0) = 0
    rw [ite_eq_right different]
termination_by g.val
decreasing_by exact child_lt _ _

private theorem basis_sum {U : Type} [Fintype U] (u : U) (env : U → ℝ) :
    (∑ j, basisCoeff u j * env j) = env u := by
  classical
  rw [Finset.sum_eq_single u]
  · simp [basisCoeff]
  · intro j _ different
    simp [basisCoeff, different]
  · simp

/-- The cut form reproduces the value of a gate when its input coordinates and the
nonlinear coordinates up to that gate hold the circuit values. -/
theorem cutAffine_eq_of_known [Fintype V] (C : Circuit V s) (g : Fin s) (w : V → ℝ)
    (env : CutInputs C → ℝ) (inputs : ∀ v, env (.inl v) = w v)
    (nonlinear : ∀ m : ↥C.nonlinearGates, m.val.val ≤ g.val → env (.inr m) = eval C w m.val) :
    cutBias C g + (∑ u, cutCoeff C g u * env u) = eval C w g := by
  rw [cutBias, cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 + (∑ u, basisCoeff (.inl i) u * env u) = _
    rw [basis_sum, zero_add, inputs i, eval, gate]
  | affine bias weight nonneg =>
    have inner (p : Fin g.val) := cutAffine_eq_of_known C (child g p) w env inputs
      (fun m earlier => nonlinear m (earlier.trans (child_lt g p).le))
    rw [eval, gate]
    calc
      _ = bias + ∑ p : Fin g.val, weight p *
          (cutBias C (child g p) + ∑ u, cutCoeff C (child g p) u * env u) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (CutInputs C)))]
      _ = _ := by simp only [inner]
  | nonlinear f mono l r =>
    let m : ↥C.nonlinearGates := ⟨g, (C.mem_nonlinearGates g).2 (by simp [Circuit.isNonlinear, gate])⟩
    have coefficients (u : CutInputs C) :
        (match u with
          | .inl _ => 0
          | .inr p => if p.val = g then 1 else 0 : ℝ) = basisCoeff (.inr m) u := by
      cases u <;> simp [basisCoeff, m, Subtype.ext_iff]
    change 0 + (∑ u : CutInputs C,
        (match u with
          | .inl _ => 0
          | .inr p => if p.val = g then 1 else 0) * env u) = eval C w g
    simp only [coefficients, zero_add, basis_sum]
    exact nonlinear m le_rfl
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.AffineMonotone
