import InternalNotMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- The largest number of NOT gates on a dependency path ending at a wire.
An affine gate depends only on predecessors with positive coefficients. -/
noncomputable def wireNotDepth (C : Circuit V s) (g : Fin s) : ℕ :=
  match C.gates g with
  | .mono (.input _) => 0
  | .mono (.affine _ weight _) =>
    (Finset.univ.filter (fun a : Fin g.val => 0 < weight a)).sup (fun a => wireNotDepth C (child g a))
  | .mono (.nonlinear _ _ l r) => max (wireNotDepth C (child g l)) (wireNotDepth C (child g r))
  | .neg a => wireNotDepth C (child g a) + 1
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem wireNotDepth_neg (C : Circuit V s) (g : Fin s) (a : Fin g.val) (gate : C.gates g = .neg a) :
    wireNotDepth C g = wireNotDepth C (child g a) + 1 := by
  conv_lhs => rw [wireNotDepth, gate]

theorem wireNotDepth_pos_of_not (C : Circuit V s) (g : Fin s) (hg : g ∈ C.notGates) :
    0 < wireNotDepth C g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp hg
  rw [wireNotDepth_neg C g a gate]
  exact Nat.zero_lt_succ _

private theorem wireNotDepth_affine_child_le (C : Circuit V s) (g : Fin s) (bias : ℝ)
    (weight : Fin g.val → ℝ) (nonneg : ∀ a, 0 ≤ weight a)
    (gate : C.gates g = .mono (.affine bias weight nonneg))
    (a : Fin g.val) (positive : 0 < weight a) : wireNotDepth C (child g a) ≤ wireNotDepth C g := by
  conv_rhs => rw [wireNotDepth, gate]
  exact Finset.le_sup (f := fun p : Fin g.val => wireNotDepth C (child g p))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, positive⟩)

/-- Once all relevant NOT values agree, the remaining gates compare monotonically. -/
theorem eval_le_of_notDepth_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z) (g : Fin s)
    (agree : ∀ j ∈ C.notGates, wireNotDepth C j ≤ wireNotDepth C g → eval C w j = eval C z j) :
    eval C w g ≤ eval C z g := by
  cases gate : C.gates g with
  | neg a => exact (agree g ((C.mem_notGates_iff g).mpr ⟨a,gate⟩) le_rfl).le
  | mono op =>
    have agreesAt (a : Fin g.val) (depth_le : wireNotDepth C (child g a) ≤ wireNotDepth C g)
        (j : Fin s) (member : j ∈ C.notGates) (depth_j : wireNotDepth C j ≤ wireNotDepth C (child g a)) :
        eval C w j = eval C z j := agree j member (depth_j.trans depth_le)
    conv_lhs => rw [eval, gate]
    conv_rhs => rw [eval, gate]
    cases op with
    | input i => exact ordered i
    | affine bias weight nonneg =>
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro a _
      by_cases positive : 0 < weight a
      · have shallow := wireNotDepth_affine_child_le C g bias weight nonneg gate a positive
        exact mul_le_mul_of_nonneg_left
          (eval_le_of_notDepth_eq C w z ordered (child g a) (agreesAt a shallow)) (nonneg a)
      · have zero : weight a = 0 := le_antisymm (le_of_not_gt positive) (nonneg a)
        simp [zero]
    | nonlinear f mono l r =>
      have depth : wireNotDepth C g = max (wireNotDepth C (child g l)) (wireNotDepth C (child g r)) := by
        conv_lhs => rw [wireNotDepth, gate]
      have shallowL : wireNotDepth C (child g l) ≤ wireNotDepth C g := by rw [depth]; exact le_max_left _ _
      have shallowR : wireNotDepth C (child g r) ≤ wireNotDepth C g := by rw [depth]; exact le_max_right _ _
      exact mono ⟨eval_le_of_notDepth_eq C w z ordered (child g l) (agreesAt l shallowL),
        eval_le_of_notDepth_eq C w z ordered (child g r) (agreesAt r shallowR)⟩
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_not_antitone_of_depth_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z)
    (g : Fin s) (hg : g ∈ C.notGates)
    (earlier : ∀ j ∈ C.notGates, wireNotDepth C j < wireNotDepth C g → eval C w j = eval C z j) :
    eval C z g ≤ eval C w g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp hg
  have shallow : wireNotDepth C (child g a) < wireNotDepth C g := by
    rw [wireNotDepth_neg C g a gate]
    exact Nat.lt_succ_self _
  have operand := eval_le_of_notDepth_eq C w z ordered (child g a)
    (fun j member hj => earlier j member (lt_of_le_of_lt hj shallow))
  conv_lhs => rw [eval, gate]
  conv_rhs => rw [eval, gate]
  exact sub_le_sub_left operand 1

end PEqualNP.ResolutionCover.InternalNot
