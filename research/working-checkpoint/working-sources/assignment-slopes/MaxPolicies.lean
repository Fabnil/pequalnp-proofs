import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- A choice of one parent at every counted maximum. -/
abbrev MaxPolicy (C : Circuit V s) := ↥C.nonlinearGates → Bool

private def policyBit (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : Bool :=
  if h : g ∈ C.nonlinearGates then p ⟨g, h⟩ else false

/-- Evaluate the affine computation obtained by fixing the maximum choices. -/
noncomputable def policyEval (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .affine bias weight _ => bias + ∑ j : Fin g.val, weight j * policyEval C p w (child g j)
  | .nonlinear _ _ l r => policyEval C p w (child g (if policyBit C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem policyEval_step (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) :
    policyEval C p w g = match C.gates g with
      | .input i => w i
      | .affine bias weight _ => bias + ∑ j : Fin g.val, weight j * policyEval C p w (child g j)
      | .nonlinear _ _ l r => policyEval C p w (child g (if policyBit C p g then l else r)) := by
  rw [policyEval]

theorem policyEval_le (C : Circuit V s) (maxOnly : MaxOnly C) (p : MaxPolicy C)
    (w : V → ℝ) (g : Fin s) : policyEval C p w g ≤ eval C w g := by
  rw [policyEval]
  cases gate : C.gates g with
  | input i => rw [eval, gate]
  | affine bias weight nonneg =>
    rw [eval, gate]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (policyEval_le C maxOnly p w (child g j)) (nonneg j))
  | nonlinear f mono l r =>
    rw [eval_max_of_gate C maxOnly w g gate]
    cases choose : policyBit C p g with
    | false =>
      simpa [choose] using
        (policyEval_le C maxOnly p w (child g r)).trans (le_max_right (eval C w (child g l)) _)
    | true =>
      simpa [choose] using
        (policyEval_le C maxOnly p w (child g l)).trans (le_max_left _ (eval C w (child g r)))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private noncomputable def maximizingPolicy (C : Circuit V s) (w : V → ℝ) : MaxPolicy C :=
  fun g => match C.gates g.val with
    | .input _ | .affine _ _ _ => false
    | .nonlinear _ _ l r => decide (eval C w (child g.val r) ≤ eval C w (child g.val l))

private theorem policyEval_maximizing (C : Circuit V s) (maxOnly : MaxOnly C)
    (w : V → ℝ) (g : Fin s) : policyEval C (maximizingPolicy C w) w g = eval C w g := by
  rw [policyEval]
  cases gate : C.gates g with
  | input i => rw [eval, gate]
  | affine bias weight nonneg =>
    rw [eval, gate]
    apply congrArg (fun z : ℝ => bias + z)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [policyEval_maximizing C maxOnly w (child g j)]
  | nonlinear f mono l r =>
    have counted : g ∈ C.nonlinearGates := (C.mem_nonlinearGates g).mpr
      (by simp [Circuit.isNonlinear, gate])
    have choice : policyBit C (maximizingPolicy C w) g =
        decide (eval C w (child g r) ≤ eval C w (child g l)) := by
      simp [policyBit, counted, maximizingPolicy, gate]
    rw [choice, eval_max_of_gate C maxOnly w g gate]
    by_cases left : eval C w (child g r) ≤ eval C w (child g l)
    · simpa [left, max_eq_left left] using policyEval_maximizing C maxOnly w (child g l)
    · have right : eval C w (child g l) ≤ eval C w (child g r) := le_of_not_ge left
      simpa [left, max_eq_right right] using policyEval_maximizing C maxOnly w (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem exists_exact_policy (C : Circuit V s) (maxOnly : MaxOnly C) (w : V → ℝ) :
    ∃ p : MaxPolicy C, ∀ g, policyEval C p w g = eval C w g :=
  ⟨maximizingPolicy C w, policyEval_maximizing C maxOnly w⟩

/-- Fixing all choices leaves an affine function, which preserves pairwise sums
of inputs in this four-evaluation identity. -/
theorem policyEval_modular (C : Circuit V s) (p : MaxPolicy C) (g : Fin s)
    {x y i u : V → ℝ} (same : ∀ v, x v + y v = i v + u v) :
    policyEval C p x g + policyEval C p y g = policyEval C p i g + policyEval C p u g := by
  rw [policyEval_step C p x g, policyEval_step C p y g,
    policyEval_step C p i g, policyEval_step C p u g]
  cases C.gates g with
  | input v => exact same v
  | affine bias weight nonneg =>
    have sums :
        (∑ j : Fin g.val, weight j * (policyEval C p x (child g j) + policyEval C p y (child g j))) =
        (∑ j : Fin g.val, weight j * (policyEval C p i (child g j) + policyEval C p u (child g j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [policyEval_modular C p (child g j) same]
    simp only [mul_add, Finset.sum_add_distrib] at sums
    linarith only [sums]
  | nonlinear f mono l r =>
    exact policyEval_modular C p (child g (if policyBit C p g then l else r)) same
termination_by g.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.Assignment
