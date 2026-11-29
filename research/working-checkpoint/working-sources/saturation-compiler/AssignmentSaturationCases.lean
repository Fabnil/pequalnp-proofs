import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.Assignment

open MonotoneReal (binary bitValue inputWeights projectInput)
open scoped BigOperators

@[simp] theorem matrix_inputWeights_true (n r : ℕ) :
    inputWeights (matrixWires n r) (fun _ => true) = (fun _ => 1) := by
  funext t
  rfl

private theorem perfect_true (n : ℕ) :
    BipartitePerfect (fun _ : Fin n × Fin n => true) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

private theorem matrix_weights_le_one (n : ℕ) (x : (Fin n × Fin n) → Bool) :
    inputWeights (matrixWires n 1) x ≤ (fun _ => 1) := by
  intro t
  change bitValue (x t.2) ≤ 1
  cases x t.2 <;> simp [bitValue]

/-- Once perfect inputs are saturated, the usual two-sided error gap puts all
capped inputs strictly below the all-one value. -/
theorem matrix_saturation_of_exact_positives (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : 2 * ε < (n : ℝ) - (q : ℝ)) (approx : Approximates n 1 F ε)
    (saturated : ∀ x, BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1))
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  refine ⟨saturated x, ?_⟩
  intro limited
  have gap' : 2 * ε < ((1 : ℕ) : ℝ) * ((n : ℝ) - (q : ℝ)) := by
    simpa only [Nat.cast_one, one_mul] using gap
  have top := (matrix_assignment_gap n 1 q F ε gap' approx (fun _ => true)).1 (perfect_true n)
  have below := (matrix_assignment_gap n 1 q F ε gap' approx x).2 limited
  simpa only [matrix_inputWeights_true] using below.trans_le top

/-- Calibration at the all-one input lets the entire gap `n-q` absorb the
upper error on capped inputs. -/
theorem matrix_saturation_of_calibration (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : ε < (n : ℝ) - (q : ℝ)) (mono : Monotone F) (peak : F (fun _ => 1) = (n : ℝ))
    (lower : ∀ x, BipartitePerfect x → (n : ℝ) ≤ F (inputWeights (matrixWires n 1) x))
    (upper : ∀ x, AtMostMatched q x → F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) + ε)
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  constructor
  · intro perfect
    apply le_antisymm (mono (matrix_weights_le_one n x))
    rw [peak]
    exact lower x perfect
  · intro limited
    rw [peak]
    linarith only [upper x limited, gap]

/-- A calibrated majorant of assignment scores is saturated on all perfect inputs. -/
theorem matrix_saturation_of_calibrated_majorant (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : ε < (n : ℝ) - (q : ℝ)) (mono : Monotone F) (peak : F (fun _ => 1) = (n : ℝ))
    (majorant : ∀ x P, score (inputWeights (matrixWires n 1) x) P ≤ F (inputWeights (matrixWires n 1) x))
    (approx : Approximates n 1 F ε) (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  apply matrix_saturation_of_calibration n q F ε gap mono peak _ _ x
  · rintro y ⟨p, edges⟩
    have exact_score : score (inputWeights (matrixWires n 1) y) (fun _ => p) = (n : ℝ) := by
      simp [score, matrixWires, inputWeights, projectInput, binary, bitValue, edges, nsmul_eq_mul]
    exact exact_score ▸ majorant y (fun _ => p)
  · intro y limited
    simpa only [Nat.cast_one, one_mul] using (matrix_assignment_caps n 1 q F ε approx y).2 limited

/-- An integer-valued binary approximation of sufficiently small error is
exact on matrices with a perfect assignment. -/
theorem integer_matrix_value_on_perfect (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have atMost : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using
      (Finset.univ.filter (fun i : Fin n => x (i, p i) = true)).card_le_univ
  obtain ⟨lo, hi⟩ := matrix_assignment_caps n 1 n F ε approx x
  have lower : (n : ℝ) - ε ≤ F (inputWeights (matrixWires n 1) x) := by
    simpa only [Nat.cast_one, one_mul] using lo perfect
  have upper : F (inputWeights (matrixWires n 1) x) ≤ (n : ℝ) + ε := by
    simpa only [Nat.cast_one, one_mul] using hi atMost
  obtain ⟨z, hz⟩ := integral x
  have lowReal : ((n : ℤ) : ℝ) - 1 < (z : ℝ) := by
    rw [Int.cast_natCast, ← hz]
    linarith only [lower, small]
  have highReal : (z : ℝ) < ((n : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast, ← hz]
    linarith only [upper, small]
  have lowInt : (n : ℤ) - 1 < z := by exact_mod_cast lowReal
  have highInt : z < (n : ℤ) + 1 := by exact_mod_cast highReal
  have same : z = (n : ℤ) := by omega
  simpa only [same, Int.cast_natCast] using hz

theorem matrix_saturation_of_integer_positives (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = F (fun _ => 1) := by
  have value := integer_matrix_value_on_perfect n F ε small approx integral x perfect
  have top := integer_matrix_value_on_perfect n F ε small approx integral (fun _ => true) (perfect_true n)
  simpa only [matrix_inputWeights_true] using value.trans top.symm

/-- Integrality preserves the entire integer gap between perfect and capped scores. -/
theorem matrix_saturation_of_integral_gap (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (gap : q < n) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  refine ⟨matrix_saturation_of_integer_positives n F ε small approx integral x, ?_⟩
  intro limited
  have upper : F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) + ε := by
    simpa only [Nat.cast_one, one_mul] using (matrix_assignment_caps n 1 q F ε approx x).2 limited
  obtain ⟨z, value⟩ := integral x
  have strictReal : (z : ℝ) < ((q : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast, ← value]
    linarith only [upper, small]
  have strictInt : z < (q : ℤ) + 1 := by exact_mod_cast strictReal
  have integralUpper : z ≤ (q : ℤ) := by omega
  have capped : F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) := by
    rw [value]
    exact_mod_cast integralUpper
  have top := integer_matrix_value_on_perfect n F ε small approx integral (fun _ => true) (perfect_true n)
  rw [matrix_inputWeights_true] at top
  rw [top]
  exact capped.trans_lt (by exact_mod_cast gap)

end PEqualNP.ResolutionCover.Assignment
