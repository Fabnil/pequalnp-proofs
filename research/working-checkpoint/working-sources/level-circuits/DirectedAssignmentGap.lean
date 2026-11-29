import MonotoneAffineGateBounds

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def matrixWires (n r : ℕ) : Input n r → Bool ⊕ (Fin n × Fin n) :=
  fun t => .inr t.2

def BipartitePerfect {n : ℕ} (x : (Fin n × Fin n) → Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, x (i, p i) = true

private theorem matrix_weight {n r : ℕ} (x : (Fin n × Fin n) → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (matrixWires n r) x t = MonotoneReal.bitValue (x t.2) := rfl

private theorem matrix_binary_weights {n r : ℕ} (x : (Fin n × Fin n) → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (matrixWires n r) x t = 0 ∨
      MonotoneReal.inputWeights (matrixWires n r) x t = 1 := by
  rw [matrix_weight]
  cases x t.2 <;> simp [MonotoneReal.bitValue]

private theorem matrix_deficit {n r : ℕ} {x : (Fin n × Fin n) → Bool}
    (none : ¬ BipartitePerfect x) (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (matrixWires n r) x (block, (i, p i))) ≤ (n : ℝ) - 1 := by
  obtain ⟨i, off⟩ : ∃ i, x (i, p i) = false := by
    by_contra noOff
    apply none
    refine ⟨p, fun i => ?_⟩
    cases value : x (i, p i)
    · exact (noOff ⟨i, value⟩).elim
    · rfl
  let cost (j : Fin n) := MonotoneReal.inputWeights (matrixWires n r) x (block, (j, p j))
  have cost_zero : cost i = 0 := by simp [cost, matrix_weight, off, MonotoneReal.bitValue]
  have nonnegative (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ 1 - cost j := by
    rcases matrix_binary_weights x (block, (j, p j)) with zero | one
    · simp [cost, zero]
    · simp [cost, one]
  have deficit : (1 : ℝ) ≤ ∑ j, (1 - cost j) := by
    simpa only [cost_zero, sub_zero] using Finset.single_le_sum nonnegative (Finset.mem_univ i)
  have form : (∑ j, (1 - cost j)) = (n : ℝ) - ∑ j, cost j := by
    simp [Finset.sum_sub_distrib]
  change (∑ j, cost j) ≤ (n : ℝ) - 1
  linarith

/-- Repeating a binary matrix separates a perfect assignment from all other inputs. -/
theorem matrix_assignment_threshold (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2*ε < (r : ℝ)) (approx : Approximates n r F ε) (x : (Fin n × Fin n) → Bool) :
    (r : ℝ)*(n : ℝ)-(r : ℝ)/2 ≤ F (MonotoneReal.inputWeights (matrixWires n r) x) ↔
      BipartitePerfect x := by
  constructor
  · intro high
    by_contra none
    obtain ⟨P, upper⟩ := (approx _ (matrix_binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (matrixWires n r) x) P ≤
        (r : ℝ)*(n : ℝ)-(r : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, ((n : ℝ)-1) := Finset.sum_le_sum fun block _ =>
          matrix_deficit none block (P block)
        _ = _ := by simp [nsmul_eq_mul]
    linarith
  · rintro ⟨p, edges⟩
    have exact_score : score (MonotoneReal.inputWeights (matrixWires n r) x) (fun _ => p) =
        (r : ℝ)*(n : ℝ) := by
      simp [score, matrix_weight, edges, MonotoneReal.bitValue, nsmul_eq_mul]
    have lower := (approx _ (matrix_binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    linarith

def AtMostMatched {n : ℕ} (q : ℕ) (x : (Fin n × Fin n) → Bool) : Prop :=
  ∀ p : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => x (i, p i) = true)).card ≤ q

private theorem matrix_block_score {n r : ℕ} (x : (Fin n × Fin n) → Bool)
    (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (matrixWires n r) x (block, (i, p i))) =
      ((Finset.univ.filter (fun i => x (i, p i) = true)).card : ℝ) := by
  calc
    _ = ∑ i : Fin n, if x (i, p i) = true then (1 : ℝ) else 0 := by
      simp [matrix_weight, MonotoneReal.bitValue]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- If each negative assignment uses at most `q` enabled entries, the score gap is `r*(n-q)`. -/
theorem matrix_assignment_gap (n r q : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2*ε < (r : ℝ)*((n : ℝ)-(q : ℝ))) (approx : Approximates n r F ε)
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x →
      (r : ℝ)*((n : ℝ)+(q : ℝ))/2 ≤ F (MonotoneReal.inputWeights (matrixWires n r) x)) ∧
    (AtMostMatched q x →
      F (MonotoneReal.inputWeights (matrixWires n r) x) < (r : ℝ)*((n : ℝ)+(q : ℝ))/2) := by
  rw [mul_sub] at gap
  constructor
  · rintro ⟨p, edges⟩
    have exact_score : score (MonotoneReal.inputWeights (matrixWires n r) x) (fun _ => p) =
        (r : ℝ)*(n : ℝ) := by
      simp [score, matrix_block_score, edges, nsmul_eq_mul]
    have lower := (approx _ (matrix_binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    rw [mul_add]
    linarith
  · intro few
    obtain ⟨P, upper⟩ := (approx _ (matrix_binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (matrixWires n r) x) P ≤ (r : ℝ)*(q : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, (q : ℝ) := Finset.sum_le_sum fun block _ => by
          rw [matrix_block_score]
          exact Nat.cast_le.mpr (few (P block))
        _ = _ := by simp [nsmul_eq_mul]
    rw [mul_add]
    linarith

end PEqualNP.ResolutionCover.Assignment
