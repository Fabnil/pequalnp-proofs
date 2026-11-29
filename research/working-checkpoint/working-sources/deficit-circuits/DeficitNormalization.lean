import RoundedMonotoneAssignment

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Every nonlinear gate applies the ordinary binary maximum. -/
def MaxOnly (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
    C.gates g = .nonlinear f mono l r → ∀ z, f z = max z.1 z.2

noncomputable def baseline (C : Circuit V s) (g : Fin s) : ℝ :=
  eval C (fun _ => 1) g

noncomputable def deficitSlack (C : Circuit V s) (g : Fin s) (p : Fin g.val) : ℝ :=
  baseline C g - baseline C (child g p)

noncomputable def minPlus (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  min (z.1 + a) (z.2 + b)

theorem monotone_minPlus (a b : ℝ) : Monotone (minPlus a b) := by
  intro z z' le
  exact min_le_min (add_le_add le.1 le_rfl) (add_le_add le.2 le_rfl)

/-- Convert a max-only circuit to deficits from the all-one evaluation, keeping
the gate order, affine coefficients, and nonlinear operands. -/
noncomputable def Circuit.deficit (C : Circuit V s) : Circuit V s where
  gates g := match C.gates g with
    | .input i => .input i
    | .affine _ weight nonneg => .affine 0 weight nonneg
    | .nonlinear _ _ l r =>
      .nonlinear (minPlus (deficitSlack C g l) (deficitSlack C g r)) (monotone_minPlus _ _) l r
  output := C.output

theorem deficit_nonlinearGates (C : Circuit V s) :
    C.deficit.nonlinearGates = C.nonlinearGates := by
  ext g
  simp only [Circuit.mem_nonlinearGates]
  unfold Circuit.isNonlinear
  cases gate : C.gates g <;> simp [Circuit.deficit, gate]

theorem deficit_cutBias_zero (C : Circuit V s) (g : Fin s) : cutBias C.deficit g = 0 := by
  rw [cutBias]
  cases gate : C.gates g with
  | input i => simp [Circuit.deficit, gate]
  | affine bias weight nonneg =>
    have shape : C.deficit.gates g = .affine 0 weight nonneg := by simp [Circuit.deficit, gate]
    rw [shape]
    change 0 + (∑ p : Fin g.val, weight p * cutBias C.deficit (child g p)) = 0
    rw [zero_add]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [deficit_cutBias_zero C (child g p), mul_zero]
  | nonlinear f mono l r => simp [Circuit.deficit, gate]
termination_by g.val
decreasing_by exact child_lt _ _

theorem eval_deficit_step (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    eval C.deficit w g = match C.gates g with
      | .input i => w i
      | .affine _ weight _ => ∑ p : Fin g.val, weight p * eval C.deficit w (child g p)
      | .nonlinear _ _ l r => minPlus (deficitSlack C g l) (deficitSlack C g r)
          (eval C.deficit w (child g l), eval C.deficit w (child g r)) := by
  rw [eval]
  cases gate : C.gates g <;> simp [Circuit.deficit, gate]

theorem eval_max_of_gate (C : Circuit V s) (maxOnly : MaxOnly C) (w : V → ℝ) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  exact maxOnly g f mono l r gate _

theorem nonlinear_slacks (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    0 ≤ deficitSlack C g l ∧ 0 ≤ deficitSlack C g r ∧
      min (deficitSlack C g l) (deficitSlack C g r) = 0 := by
  have base : baseline C g = max (baseline C (child g l)) (baseline C (child g r)) :=
    eval_max_of_gate C maxOnly (fun _ => 1) g gate
  unfold deficitSlack
  rw [base]
  refine ⟨sub_nonneg.mpr (le_max_left _ _), sub_nonneg.mpr (le_max_right _ _), ?_⟩
  rcases le_total (baseline C (child g l)) (baseline C (child g r)) with le | le
  · rw [max_eq_right le, sub_self, min_eq_right (sub_nonneg.mpr le)]
  · rw [max_eq_left le, sub_self, min_eq_left (sub_nonneg.mpr le)]

theorem deficit_nonlinear_shape (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.deficit.gates g = .nonlinear f mono l r) :
    f = minPlus (deficitSlack C g l) (deficitSlack C g r) ∧
      0 ≤ deficitSlack C g l ∧ 0 ≤ deficitSlack C g r ∧
        min (deficitSlack C g l) (deficitSlack C g r) = 0 := by
  cases original : C.gates g with
  | input i => simp [Circuit.deficit, original] at gate
  | affine bias weight nonneg => simp [Circuit.deficit, original] at gate
  | nonlinear f' mono' l' r' =>
    have shape : Gate.nonlinear (V := V) (minPlus (deficitSlack C g l') (deficitSlack C g r'))
        (monotone_minPlus _ _) l' r' = Gate.nonlinear f mono l r := by
      simpa only [Circuit.deficit, original] using gate
    obtain ⟨same, sameL, sameR⟩ := Gate.nonlinear.inj shape
    subst l
    subst r
    exact ⟨same.symm, nonlinear_slacks C maxOnly g original⟩

private theorem sub_max_eq_min (c a b : ℝ) : c - max a b = min (c-a) (c-b) := by
  rcases le_total a b with le | le
  · rw [max_eq_right le, min_eq_right (sub_le_sub_left le c)]
  · rw [max_eq_left le, min_eq_left (sub_le_sub_left le c)]

/-- The deficit circuit computes each original wire's exact drop from its all-one value. -/
theorem eval_deficit (C : Circuit V s) (maxOnly : MaxOnly C) (x : V → ℝ) (g : Fin s) :
    eval C.deficit (fun i => 1-x i) g = baseline C g - eval C x g := by
  rw [eval_deficit_step]
  cases gate : C.gates g with
  | input i =>
    have base : baseline C g = 1 := by rw [baseline, eval, gate]
    have value : eval C x g = x i := by rw [eval, gate]
    rw [base, value]
  | affine bias weight nonneg =>
    have original (w : V → ℝ) :
        eval C w g = bias + ∑ p : Fin g.val, weight p * eval C w (child g p) := by
      rw [eval, gate]
    have base : baseline C g = bias + ∑ p : Fin g.val, weight p * baseline C (child g p) :=
      original (fun _ => 1)
    have inner (p : Fin g.val) := eval_deficit C maxOnly x (child g p)
    rw [base, original x]
    simp only [inner, mul_sub, Finset.sum_sub_distrib]
    ring
  | nonlinear f mono l r =>
    have left := eval_deficit C maxOnly x (child g l)
    have right := eval_deficit C maxOnly x (child g r)
    change minPlus (deficitSlack C g l) (deficitSlack C g r)
      (eval C.deficit (fun i => 1-x i) (child g l),
       eval C.deficit (fun i => 1-x i) (child g r)) = _
    rw [eval_max_of_gate C maxOnly x g gate, sub_max_eq_min, left, right]
    simp only [minPlus, deficitSlack]
    congr 1 <;> ring
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_deficit_zero (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s) :
    eval C.deficit (fun _ => 0) g = 0 := by
  simpa only [baseline, sub_self] using eval_deficit C maxOnly (fun _ => 1) g

end PEqualNP.ResolutionCover.AffineMonotone
