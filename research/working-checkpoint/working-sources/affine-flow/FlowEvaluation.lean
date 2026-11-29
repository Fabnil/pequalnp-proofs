import ScaledCircuit

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : ℕ}

private theorem maximum_split {C : Circuit V s} {root : Fin s} {z : Flow s}
    (feasible : Feasible C root z) {g : Fin s} {l r : Fin g.val}
    (gate : C.gates g = .maximum l r) : 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g :=
  feasible.split g ((C.mem_maximumGates g).2 (by simp [Circuit.isMaximum, gate]))

/-- Only the maximum gates impose sign inequalities. The other sign constraints
follow from conservation and the gate equations in reverse topological order. -/
theorem flow_nonneg (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (g : Fin s) :
    0 ≤ use z g ∧ 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
  suffices steps : ∀ d (p : Fin s), s - p.val = d →
      0 ≤ use z p ∧ 0 ≤ leftUse z p ∧ 0 ≤ rightUse z p from steps _ g rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d smaller =>
    intro p depth
    have mass_nonneg : 0 ≤ use z p := by
      rw [feasible.mass p]
      apply add_nonneg
      · unfold impulse
        split <;> norm_num
      · unfold incoming
        refine Finset.sum_nonneg fun q _ => add_nonneg ?_ ?_
        · split
          · rename_i reads
            have earlier := left_before C q p reads
            have bound := q.isLt
            have less : s - q.val < d := by omega
            exact (smaller _ less q rfl).2.1
          · exact le_rfl
        · split
          · rename_i reads
            have earlier := right_before C q p reads
            have bound := q.isLt
            have less : s - q.val < d := by omega
            exact (smaller _ less q rfl).2.2
          · exact le_rfl
    refine ⟨mass_nonneg, ?_⟩
    have rates := feasible.localEq p
    cases gate : C.gates p with
    | input i =>
      simp only [gateEquations, gate] at rates
      simp [rates.1, rates.2]
    | constant c =>
      simp only [gateEquations, gate] at rates
      simp [rates.1, rates.2]
    | maximum l r => exact maximum_split feasible gate
    | add l r =>
      simp only [gateEquations, gate] at rates
      rw [rates.1, rates.2]
      exact ⟨mass_nonneg, mass_nonneg⟩
    | scale c positive t =>
      simp only [gateEquations, gate] at rates
      rw [rates.1, rates.2]
      exact ⟨mul_nonneg positive.le mass_nonneg, le_rfl⟩

theorem flow_slopes_nonneg (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (i : V) : 0 ≤ flowPoint C z (some i) := by
  classical
  simp only [flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C root z feasible g).1 ?_
  cases gate : C.gates g <;> simp [Circuit.leafVector, gate]
  split <;> norm_num

/-- The local contribution of the leaf and the two operand occurrences. -/
noncomputable def localValue [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ)
    (g : Fin s) : ℝ :=
  use z g * affineEval w (C.leafVector g) +
    leftUse z g * (C.leftChild g).elim 0 (eval C w) +
    rightUse z g * (C.rightChild g).elim 0 (eval C w)

private noncomputable def edgeValue (C : Circuit V s) (z : Flow s) (x : Fin s → ℝ)
    (g : Fin s) : ℝ :=
  leftUse z g * (C.leftChild g).elim 0 x + rightUse z g * (C.rightChild g).elim 0 x

private theorem leaf_eval_sum [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ) :
    affineEval w (flowPoint C z) = ∑ g : Fin s, use z g * affineEval w (C.leafVector g) := by
  simp only [flowPoint, affineEval, Polytope.weightedScore, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem local_sum [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ) :
    (∑ g : Fin s, localValue C z w g) =
      affineEval w (flowPoint C z) + ∑ g : Fin s, edgeValue C z (eval C w) g := by
  calc
    _ = ∑ g : Fin s, (use z g * affineEval w (C.leafVector g) + edgeValue C z (eval C w) g) :=
      Finset.sum_congr rfl fun g _ => by simp only [localValue, edgeValue, add_assoc]
    _ = _ := by rw [Finset.sum_add_distrib, ← leaf_eval_sum]

private theorem use_option_sum (o : Option (Fin s)) (amount : ℝ) (x : Fin s → ℝ) :
    (∑ g : Fin s, (if o = some g then amount else 0) * x g) = amount * o.elim 0 x := by
  cases o with
  | none => simp
  | some g =>
    rw [Finset.sum_eq_single g]
    · simp
    · intro q _ different
      simp [Ne.symm different]
    · simp

private theorem incoming_eval_sum (C : Circuit V s) (z : Flow s) (x : Fin s → ℝ) :
    (∑ g : Fin s, incoming C z g * x g) = ∑ p : Fin s, edgeValue C z x p := by
  simp only [incoming, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, use_option_sum, edgeValue]

private theorem impulse_eval_sum (root : Fin s) (x : Fin s → ℝ) :
    (∑ g : Fin s, impulse root g * x g) = x root := by
  rw [Finset.sum_eq_single root]
  · simp [impulse]
  · intro g _ different
    simp [impulse, different]
  · simp

private theorem mass_eval_sum (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (x : Fin s → ℝ) :
    (∑ g : Fin s, use z g * x g) = x root + ∑ g : Fin s, edgeValue C z x g := by
  calc
    _ = ∑ g : Fin s, (impulse root g * x g + incoming C z g * x g) :=
      Finset.sum_congr rfl fun g _ => by rw [feasible.mass g, add_mul]
    _ = _ := by rw [Finset.sum_add_distrib, impulse_eval_sum, incoming_eval_sum]

private theorem input_eval [Fintype V] (C : Circuit V s) (w : V → ℝ) (g : Fin s) (i : V)
    (gate : C.gates g = .input i) : affineEval w (C.leafVector g) = w i := by
  classical
  simp [affineEval, Polytope.weightedScore, Circuit.leafVector, gate, mul_ite]

private theorem local_nonmaximum [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) (g : Fin s)
    (notMax : ∀ l r : Fin g.val, C.gates g ≠ .maximum l r) :
    localValue C z w g = use z g * eval C w g := by
  rw [eval]
  have rates := feasible.localEq g
  cases gate : C.gates g with
  | input i =>
    simp [localValue, Circuit.leftChild, Circuit.rightChild, gate, input_eval C w g i gate]
  | constant c =>
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore]
  | maximum l r => exact (notMax l r gate).elim
  | add l r =>
    simp only [gateEquations, gate] at rates
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore, rates.1, rates.2, mul_add]
  | scale c positive t =>
    simp only [gateEquations, gate] at rates
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore, rates.1, mul_assoc, mul_left_comm, mul_comm]

private theorem local_le [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) (g : Fin s) :
    localValue C z w g ≤ use z g * eval C w g := by
  by_cases h : ∃ l r : Fin g.val, C.gates g = .maximum l r
  · obtain ⟨l, r, gate⟩ := h
    have split := maximum_split feasible gate
    have rate : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations, gate] using feasible.localEq g
    let a := eval C w (child g l)
    let b := eval C w (child g r)
    have value : eval C w g = max a b := by rw [eval, gate]
    calc
      _ = leftUse z g * a + rightUse z g * b := by
        simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
          affineEval, Polytope.weightedScore, a, b]
      _ ≤ leftUse z g * max a b + rightUse z g * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) split.1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) split.2)
      _ = _ := by rw [← add_mul, rate, value]
  · exact (local_nonmaximum C root z feasible w g fun l r gate => h ⟨l, r, gate⟩).le

theorem flow_sound [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) :
    affineEval w (flowPoint C z) ≤ eval C w root := by
  have totals : (∑ g : Fin s, localValue C z w g) ≤ ∑ g : Fin s, use z g * eval C w g :=
    Finset.sum_le_sum fun g _ => local_le C root z feasible w g
  rw [local_sum, mass_eval_sum C root z feasible (eval C w)] at totals
  exact (add_le_add_iff_right _).mp totals

theorem flow_attains_of_local [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ)
    (tight : ∀ g, localValue C z w g = use z g * eval C w g) :
    affineEval w (flowPoint C z) = eval C w root := by
  have totals : (∑ g : Fin s, localValue C z w g) = ∑ g : Fin s, use z g * eval C w g :=
    Finset.sum_congr rfl fun g _ => tight g
  rw [local_sum, mass_eval_sum C root z feasible (eval C w)] at totals
  exact add_right_cancel totals

theorem flow_attains_of_maxima [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ)
    (tight : ∀ (g : Fin s) (l r : Fin g.val), C.gates g = .maximum l r →
      localValue C z w g = use z g * eval C w g) :
    affineEval w (flowPoint C z) = eval C w root := by
  apply flow_attains_of_local C root z feasible w
  intro g
  by_cases h : ∃ l r : Fin g.val, C.gates g = .maximum l r
  · obtain ⟨l, r, gate⟩ := h
    exact tight g l r gate
  · exact local_nonmaximum C root z feasible w g fun l r gate => h ⟨l, r, gate⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
