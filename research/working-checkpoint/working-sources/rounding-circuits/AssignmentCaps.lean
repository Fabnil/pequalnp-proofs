import BoundedLevelAssignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

/-- Separate estimates on perfect and capped inputs before choosing a threshold. -/
theorem matrix_assignment_caps (n r q : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (approx : Approximates n r F ε) (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x →
      (r : ℝ)*(n : ℝ)-ε ≤ F (MonotoneReal.inputWeights (matrixWires n r) x)) ∧
    (AtMostMatched q x →
      F (MonotoneReal.inputWeights (matrixWires n r) x) ≤ (r : ℝ)*(q : ℝ)+ε) := by
  let w := MonotoneReal.inputWeights (matrixWires n r) x
  have weights (t : Input n r) : w t = MonotoneReal.bitValue (x t.2) := rfl
  have binary (t : Input n r) : w t = 0 ∨ w t = 1 := by
    rw [weights]
    cases x t.2 <;> simp [MonotoneReal.bitValue]
  have scores (P : Fin r → Equiv.Perm (Fin n)) : score w P =
      ∑ block : Fin r, ((Finset.univ.filter (fun i => x (i, P block i) = true)).card : ℝ) := by
    unfold score
    refine Finset.sum_congr rfl fun block _ => ?_
    simp only [weights, MonotoneReal.bitValue]
    rw [← Finset.sum_filter]
    simp
  obtain ⟨lower, ⟨P, upper⟩⟩ := approx w binary
  constructor
  · rintro ⟨p, edges⟩
    have witness := lower (fun _ => p)
    rw [scores] at witness
    have top : (r : ℝ)*(n : ℝ) ≤ F w+ε := by
      simpa [edges, nsmul_eq_mul] using witness
    change (r : ℝ)*(n : ℝ)-ε ≤ F w
    linarith
  · intro few
    have cap : score w P ≤ (r : ℝ)*(q : ℝ) := by
      rw [scores]
      calc
        _ ≤ ∑ _ : Fin r, (q : ℝ) := Finset.sum_le_sum fun block _ => Nat.cast_le.mpr (few (P block))
        _ = _ := by simp [nsmul_eq_mul]
    change F w ≤ (r : ℝ)*(q : ℝ)+ε
    linarith

end PEqualNP.ResolutionCover.Assignment
