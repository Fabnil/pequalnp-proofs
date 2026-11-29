import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit CutInputs MaxOnly baseline child child_lt cutBias cutCoeff
  cutCoeff_nonneg cutAffine_eq_of_known eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- The value on a Boolean mask attains its value on the all-one input. -/
def atBaseline (C : Circuit V s) (b : V → Bool) (g : Fin s) : Prop :=
  eval C (Polytope.point b) g = baseline C g

private theorem eval_bound (C : Circuit V s) {w z : V → ℝ} (le : ∀ i, w i ≤ z i)
    (g : Fin s) : eval C w g ≤ eval C z g := by
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases C.gates g with
  | input i => exact le i
  | affine bias weight nn =>
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (eval_bound C le (child g j)) (nn j))
  | nonlinear f mono l r =>
    exact mono ⟨eval_bound C le (child g l), eval_bound C le (child g r)⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_monotone (C : Circuit V s) (g : Fin s) : Monotone (fun w => eval C w g) :=
  fun _ _ le => eval_bound C le g

private theorem point_le_one (b : V → Bool) (i : V) : Polytope.point b i ≤ 1 := by
  cases bit : b i <;> simp [Polytope.point, bit]

theorem eval_point_le_baseline (C : Circuit V s) (b : V → Bool) (g : Fin s) :
    eval C (Polytope.point b) g ≤ baseline C g :=
  eval_bound C (point_le_one b) g

/-- A cut attains the baseline exactly when each positive coordinate does. -/
theorem cut_atBaseline_iff [Fintype V] (C : Circuit V s) (b : V → Bool) (g : Fin s) :
    atBaseline C b g ↔ ∀ u : CutInputs C, 0 < cutCoeff C g u →
      u.elim (fun v => b v = true) (fun m => atBaseline C b m.val) := by
  let ones : CutInputs C → ℝ := Sum.elim (fun _ => 1) (fun m => baseline C m.val)
  let masked : CutInputs C → ℝ := Sum.elim (Polytope.point b) (fun m => eval C (Polytope.point b) m.val)
  have onesEval := cutAffine_eq_of_known C g (fun _ => 1) ones (fun _ => rfl) (fun _ _ => rfl)
  have maskEval := cutAffine_eq_of_known C g (Polytope.point b) masked (fun _ => rfl) (fun _ _ => rfl)
  have coordLe (u : CutInputs C) : masked u ≤ ones u := by
    cases u with
    | inl v => exact point_le_one b v
    | inr m => exact eval_point_le_baseline C b m.val
  have saturated (u : CutInputs C) : masked u = ones u ↔
      u.elim (fun v => b v = true) (fun m => atBaseline C b m.val) := by
    cases u with
    | inl v => cases bit : b v <;> simp [masked, ones, Polytope.point, bit]
    | inr m => rfl
  let term (u : CutInputs C) := cutCoeff C g u * (ones u - masked u)
  have nonnegative (u : CutInputs C) : 0 ≤ term u :=
    mul_nonneg (cutCoeff_nonneg C g u) (sub_nonneg.mpr (coordLe u))
  have difference : baseline C g - eval C (Polytope.point b) g = ∑ u, term u := by
    change eval C (fun _ => 1) g - eval C (Polytope.point b) g = _
    rw [← onesEval, ← maskEval]
    simp only [term, mul_sub, Finset.sum_sub_distrib]
    ring
  constructor
  · intro attained u positive
    have vanish : (∑ v, term v) = 0 := by
      rw [← difference]
      exact sub_eq_zero.mpr attained.symm
    have le := Finset.single_le_sum (fun v _ => nonnegative v) (Finset.mem_univ u)
    rw [vanish] at le
    have zeroTerm : cutCoeff C g u * (ones u - masked u) = 0 := le_antisymm le (nonnegative u)
    have zeroDiff := (mul_eq_zero.mp zeroTerm).resolve_left positive.ne'
    exact (saturated u).mp (sub_eq_zero.mp zeroDiff).symm
  · intro attained
    have vanish : (∑ v, term v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases positive : 0 < cutCoeff C g v
      · have same := (saturated v).mpr (attained v positive)
        simp [term, same]
      · have zero := le_antisymm (le_of_not_gt positive) (cutCoeff_nonneg C g v)
        simp [term, zero]
    exact (sub_eq_zero.mp (difference.trans vanish)).symm

/-- A maximum attains its baseline when a baseline-maximizing parent attains
its own baseline. Both parents may qualify in a tie. -/
theorem max_atBaseline_iff (C : Circuit V s) (maxOnly : MaxOnly C) (b : V → Bool) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    atBaseline C b g ↔
      (baseline C (child g l) = baseline C g ∧ atBaseline C b (child g l)) ∨
      (baseline C (child g r) = baseline C g ∧ atBaseline C b (child g r)) := by
  have base : baseline C g = max (baseline C (child g l)) (baseline C (child g r)) :=
    eval_max_of_gate C maxOnly (fun _ => 1) g gate
  have baseLeft : baseline C (child g l) ≤ baseline C g := by rw [base]; exact le_max_left _ _
  have baseRight : baseline C (child g r) ≤ baseline C g := by rw [base]; exact le_max_right _ _
  have left := eval_point_le_baseline C b (child g l)
  have right := eval_point_le_baseline C b (child g r)
  unfold atBaseline
  rw [eval_max_of_gate C maxOnly (Polytope.point b) g gate]
  constructor
  · intro attained
    rcases le_total (eval C (Polytope.point b) (child g l))
      (eval C (Polytope.point b) (child g r)) with order | order
    · rw [max_eq_right order] at attained
      have same := le_antisymm baseRight (attained ▸ right)
      exact Or.inr ⟨same, attained.trans same.symm⟩
    · rw [max_eq_left order] at attained
      have same := le_antisymm baseLeft (attained ▸ left)
      exact Or.inl ⟨same, attained.trans same.symm⟩
  · have upper := max_le (left.trans baseLeft) (right.trans baseRight)
    rintro (⟨same, attained⟩ | ⟨same, attained⟩)
    · exact le_antisymm upper ((attained.trans same).symm.le.trans (le_max_left _ _))
    · exact le_antisymm upper ((attained.trans same).symm.le.trans (le_max_right _ _))

end PEqualNP.ResolutionCover.Assignment
