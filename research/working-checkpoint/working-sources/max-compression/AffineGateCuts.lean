import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- The coordinates available after cutting the circuit at maximum gates. -/
abbrev CutInputs (C : Circuit V s) := V ⊕ ↥C.maximumGates

private noncomputable def basisCoeff {U : Type} (u j : U) : ℝ := by
  classical
  exact if j = u then 1 else 0

noncomputable def cutBias (C : Circuit V s) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input _ | .maximum _ _ => 0
  | .constant c => c
  | .add l r => cutBias C (child g l) + cutBias C (child g r)
  | .scale c _ z => c * cutBias C (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

noncomputable def cutCoeff (C : Circuit V s) (g : Fin s) : CutInputs C → ℝ :=
  match C.gates g with
  | .input i => basisCoeff (.inl i)
  | .constant _ => 0
  | .maximum _ _ => fun u => match u with
    | .inl _ => 0
    | .inr m => if m.val = g then 1 else 0
  | .add l r => fun u => cutCoeff C (child g l) u + cutCoeff C (child g r) u
  | .scale c _ z => fun u => c * cutCoeff C (child g z) u
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem cutCoeff_nonneg (C : Circuit V s) (g : Fin s) (u : CutInputs C) :
    0 ≤ cutCoeff C g u := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 ≤ basisCoeff (.inl i) u
    unfold basisCoeff
    split <;> norm_num
  | constant c => exact le_rfl
  | maximum l r =>
    cases u with
    | inl i => exact le_rfl
    | inr m =>
      change 0 ≤ (if m.val = g then (1 : ℝ) else 0)
      split <;> norm_num
  | add l r =>
    exact add_nonneg (cutCoeff_nonneg C (child g l) u) (cutCoeff_nonneg C (child g r) u)
  | scale c positive z => exact mul_nonneg positive.le (cutCoeff_nonneg C (child g z) u)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem cutCoeff_zero_of_later (C : Circuit V s) (g : Fin s) (m : ↥C.maximumGates)
    (later : g.val < m.val.val) : cutCoeff C g (.inr m) = 0 := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i => simp [basisCoeff]
  | constant c => rfl
  | maximum l r =>
    have different : m.val ≠ g := fun eq => (lt_irrefl _ (by simpa only [eq] using later))
    change (if m.val = g then (1 : ℝ) else 0) = 0
    rw [ite_eq_right different]
  | add l r =>
    change cutCoeff C (child g l) (.inr m) + cutCoeff C (child g r) (.inr m) = 0
    rw [cutCoeff_zero_of_later C (child g l) m ((child_lt g l).trans later),
      cutCoeff_zero_of_later C (child g r) m ((child_lt g r).trans later), zero_add]
  | scale c positive z =>
    change c * cutCoeff C (child g z) (.inr m) = 0
    rw [cutCoeff_zero_of_later C (child g z) m ((child_lt g z).trans later), mul_zero]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem basis_sum {U : Type} [Fintype U] (u : U) (env : U → ℝ) :
    (∑ j, basisCoeff u j * env j) = env u := by
  classical
  rw [Finset.sum_eq_single u]
  · simp [basisCoeff]
  · intro j _ different
    simp [basisCoeff, different]
  · simp

/-- Each cut form evaluates correctly with the input values and the maximum values
at or before its gate. The environment can assign later maximum coordinates freely. -/
theorem cutAffine_eq_of_known [Fintype V] (C : Circuit V s) (g : Fin s) (w : V → ℝ)
    (env : CutInputs C → ℝ) (inputs : ∀ v, env (.inl v) = w v)
    (maxima : ∀ m : ↥C.maximumGates, m.val.val ≤ g.val → env (.inr m) = eval C w m.val) :
    cutBias C g + (∑ u, cutCoeff C g u * env u) = eval C w g := by
  rw [cutBias, cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 + (∑ u, basisCoeff (.inl i) u * env u) = _
    rw [basis_sum, zero_add, inputs i, eval, gate]
  | constant c =>
    rw [eval, gate]
    simp
  | maximum l r =>
    let m : ↥C.maximumGates := ⟨g, (C.mem_maximumGates g).2 (by simp [Circuit.isMaximum, gate])⟩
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
    exact maxima m le_rfl
  | add l r =>
    have left := cutAffine_eq_of_known C (child g l) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g l).le))
    have right := cutAffine_eq_of_known C (child g r) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g r).le))
    rw [eval, gate]
    simp only [add_mul, Finset.sum_add_distrib]
    linarith only [left, right]
  | scale c positive z =>
    have inner := cutAffine_eq_of_known C (child g z) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g z).le))
    rw [eval, gate]
    simp only [mul_assoc, ← Finset.mul_sum, ← mul_add, inner]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.ScaledMaxPlus
