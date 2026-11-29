import FlowEvaluation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Per-unit demand for the operands. A maximum sends its demand to an operand
attaining the maximum, choosing the left one on ties. -/
private noncomputable def ratios (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ × ℝ :=
  match C.gates g with
  | .input _ | .constant _ => (0, 0)
  | .maximum l r =>
    if eval C w (child g r) ≤ eval C w (child g l) then (1, 0) else (0, 1)
  | .add _ _ => (1, 1)
  | .scale c _ _ => (c, 0)

private theorem ratios_nonneg (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    0 ≤ (ratios C w g).1 ∧ 0 ≤ (ratios C w g).2 := by
  cases shape : C.gates g with
  | input i => simp [ratios, shape]
  | constant c => simp [ratios, shape]
  | maximum l r =>
    simp only [ratios, shape]
    split <;> simp
  | add l r => simp [ratios, shape]
  | scale c positive z => simp [ratios, shape, positive.le]

/-- Compute demand backwards. The two operand positions contribute independently,
including when both point to the same gate. -/
private noncomputable def demand (C : Circuit V s) (root : Fin s) (w : V → ℝ) (g : Fin s) : ℝ :=
  impulse root g + ∑ p : Fin s,
    if _earlier : g.val < p.val then
      let u := demand C root w p
      (if C.leftChild p = some g then u * (ratios C w p).1 else 0) +
        (if C.rightChild p = some g then u * (ratios C w p).2 else 0)
    else 0
termination_by s - g.val
decreasing_by have := p.isLt; omega

private theorem demand_nonneg (C : Circuit V s) (root : Fin s) (w : V → ℝ) (g : Fin s) :
    0 ≤ demand C root w g := by
  rw [demand]
  apply add_nonneg
  · unfold impulse
    split <;> norm_num
  · apply Finset.sum_nonneg
    intro p _
    by_cases earlier : g.val < p.val
    · have nonneg := demand_nonneg C root w p
      have operand := ratios_nonneg C w p
      simp only [dite_eq_left earlier]
      apply add_nonneg
      · split
        · exact mul_nonneg nonneg operand.1
        · exact le_rfl
      · split
        · exact mul_nonneg nonneg operand.2
        · exact le_rfl
    · simp [earlier]
termination_by s - g.val
decreasing_by have := p.isLt; omega

private noncomputable def optimalFlow (C : Circuit V s) (root : Fin s) (w : V → ℝ) : Flow s :=
  fun p =>
    let u := demand C root w p.1
    if p.2 = 0 then u else if p.2 = 1 then u * (ratios C w p.1).1
    else u * (ratios C w p.1).2

@[simp] private theorem optimal_use (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    use (optimalFlow C root w) g = demand C root w g := by
  simp [optimalFlow, use]

@[simp] private theorem optimal_left (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    leftUse (optimalFlow C root w) g = demand C root w g * (ratios C w g).1 := by
  simp [optimalFlow, leftUse]

@[simp] private theorem optimal_right (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    rightUse (optimalFlow C root w) g = demand C root w g * (ratios C w g).2 := by
  simp [optimalFlow, rightUse]

private theorem optimal_mass (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    use (optimalFlow C root w) g = impulse root g + incoming C (optimalFlow C root w) g := by
  simp only [optimal_use]
  rw [demand, incoming]
  refine congrArg (impulse root g + ·) (Finset.sum_congr rfl fun p _ => ?_)
  by_cases earlier : g.val < p.val
  · simp [earlier]
  · have noLeft : C.leftChild p ≠ some g := fun h => earlier (left_before C p g h)
    have noRight : C.rightChild p ≠ some g := fun h => earlier (right_before C p g h)
    simp [earlier, noLeft, noRight]

private theorem optimal_local (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    gateEquations C (optimalFlow C root w) g := by
  cases shape : C.gates g with
  | input i => simp [gateEquations, ratios, shape]
  | constant c => simp [gateEquations, ratios, shape]
  | maximum l r =>
    simp only [gateEquations, shape, optimal_use, optimal_left, optimal_right, ratios]
    split <;> simp
  | add l r => simp [gateEquations, ratios, shape]
  | scale c positive z => simp [gateEquations, ratios, shape, mul_comm]

private theorem optimum_max_value [Fintype V] (C : Circuit V s) (root g : Fin s)
    (w : V → ℝ) (l r : Fin g.val) (shape : C.gates g = .maximum l r) :
    localValue C (optimalFlow C root w) w g = use (optimalFlow C root w) g * eval C w g := by
  have leaf : C.leafVector g = 0 := by simp [Circuit.leafVector, shape]
  have zero : affineEval w (0 : Option V → ℝ) = 0 := by simp [affineEval, Polytope.weightedScore]
  have gate : eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
    rw [eval, shape]
  by_cases left : eval C w (child g r) ≤ eval C w (child g l)
  · simp [localValue, leaf, zero, ratios, shape, left, Circuit.leftChild, Circuit.rightChild, gate]
  · simp [localValue, leaf, zero, ratios, shape, left, Circuit.leftChild, Circuit.rightChild,
      gate, max_eq_right (le_of_lt (lt_of_not_ge left))]

theorem flow_attains [Fintype V] (C : Circuit V s) (root : Fin s) (w : V → ℝ) :
    ∃ z : Flow s, Feasible C root z ∧ affineEval w (flowPoint C z) = eval C w root := by
  let z := optimalFlow C root w
  have feasible : Feasible C root z := by
    refine ⟨fun g _ => ?_, fun g => optimal_local C root g w, fun g => optimal_mass C root g w⟩
    have u := demand_nonneg C root w g
    have operands := ratios_nonneg C w g
    exact ⟨by simpa [z] using mul_nonneg u operands.1, by simpa [z] using mul_nonneg u operands.2⟩
  refine ⟨z, feasible, ?_⟩
  apply flow_attains_of_maxima C root z feasible w
  exact fun g l r h => optimum_max_value C root g w l r h

end PEqualNP.ResolutionCover.ScaledMaxPlus
