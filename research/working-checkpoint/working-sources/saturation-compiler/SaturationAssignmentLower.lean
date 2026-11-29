import SaturationCompiler
import AssignmentSaturationCases

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit)
open Assignment (Input Approximates BipartitePerfect AtMostMatched atBaseline matrixWires score
  eval_monotone matrix_saturation_of_exact_positives matrix_saturation_of_calibrated_majorant
  matrix_saturation_of_integral_gap matrix_inputWeights_true matrix_assignment_caps)
open AffineMonotone (MaxOnly eval baseline)
open MonotoneReal (inputWeights)

variable {s : ℕ}

/-- A row-column mask in the input order of the circuit compiler. -/
noncomputable def matrixInput (n : ℕ) (x : Fin n × Fin n → Bool) : List Bool :=
  List.ofFn fun i => x ((Fintype.equivFin (Input n 1)).symm i).2

def AssignmentSeparator (n q : ℕ) (B : Circuit) : Prop :=
  ∀ x : Fin n × Fin n → Bool,
    (BipartitePerfect x → B.eval (matrixInput n x) = true) ∧
    (AtMostMatched q x → B.eval (matrixInput n x) = false)

/-- A Boolean lower bound that can be supplied by an independent matching theorem. -/
def AssignmentLower (n q L : ℕ) : Prop :=
  ∀ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B →
    B.output < Fintype.card (Input n 1) + B.size →
    AssignmentSeparator n q B → L ≤ B.size

theorem saturated_assignment_compiler (n q : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C)
    (separates : ∀ x : Fin n × Fin n → Bool,
      (BipartitePerfect x → eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) ∧
      (AtMostMatched q x → eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output)) :
    ∃ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B ∧
      B.output < Fintype.card (Input n 1) + B.size ∧
      B.size ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card ∧
      AssignmentSeparator n q B := by
  obtain ⟨B, shape, out, size, detects⟩ := compile_baseline_eq C maxOnly
  refine ⟨B, shape, out, ?_, ?_⟩
  · simpa only [Input, Fintype.card_prod, Fintype.card_fin, one_mul] using size
  · intro x
    let flat := fun i => x ((Fintype.equivFin (Input n 1)).symm i).2
    have decoded : (fun v => flat (Fintype.equivFin (Input n 1) v)) = fun v => x v.2 := by
      funext v
      simp [flat]
    have answer := detects flat
    rw [decoded] at answer
    change B.eval (matrixInput n x) = true ↔
      eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output at answer
    refine ⟨fun yes => answer.mpr ((separates x).1 yes), ?_⟩
    intro no
    cases bit : B.eval (matrixInput n x) with
    | false => rfl
    | true => exact (ne_of_lt ((separates x).2 no) (answer.mp bit)).elim

theorem saturated_assignment_lower_bound (n q L : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C)
    (separates : ∀ x : Fin n × Fin n → Bool,
      (BipartitePerfect x → eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) ∧
      (AtMostMatched q x → eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output))
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  obtain ⟨B, shape, out, size, computes⟩ := saturated_assignment_compiler n q C maxOnly separates
  exact (lower B shape out computes).trans size

/-- If all perfect matrices attain the baseline, both additive error margins
are available to separate the capped negative inputs. -/
theorem saturated_approx_assignment_lower_bound (n q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (saturated : ∀ x, BipartitePerfect x →
      eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output)
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_exact_positives n q (fun w => eval C w C.output) ε gap approx saturated)
    lower

private theorem exact_matrix_value_on_perfect (n : ℕ) (F : (Input n 1 → ℝ) → ℝ)
    (approx : Approximates n 1 F 0) (x : Fin n × Fin n → Bool) (yes : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have atMost : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using (Finset.univ.filter (fun i : Fin n => x (i,p i) = true)).card_le_univ
  obtain ⟨lo, hi⟩ := matrix_assignment_caps n 1 n F 0 approx x
  apply le_antisymm
  · simpa only [Nat.cast_one, one_mul, add_zero] using hi atMost
  · simpa only [Nat.cast_one, one_mul, sub_zero] using lo yes

theorem exact_assignment_lower_bound (n q L : ℕ) (gap : q<n)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (approx : Approximates n 1 (fun w => eval C w C.output) 0) (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  apply saturated_approx_assignment_lower_bound n q L C maxOnly 0 _ approx _ lower
  · have castGap : (q : ℝ) < (n : ℝ) := Nat.cast_lt.mpr gap
    linarith only [castGap]
  · intro x yes
    have topYes : BipartitePerfect (fun _ : Fin n × Fin n => true) := ⟨Equiv.refl _, fun _ => rfl⟩
    have value := exact_matrix_value_on_perfect n _ approx x yes
    have top := exact_matrix_value_on_perfect n _ approx (fun _ => true) topYes
    simpa only [baseline, matrix_inputWeights_true] using value.trans top.symm

theorem integral_assignment_lower_bound (n q L : ℕ) (gap : q<n)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (integral : ∀ x, ∃ z : ℤ, eval C (inputWeights (matrixWires n 1) x) C.output = (z : ℝ))
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_integral_gap n q (fun w => eval C w C.output) ε small gap approx integral)
    lower

/-- A calibrated one-sided overestimate has the full linear gap on the negative side. -/
theorem calibrated_assignment_lower_bound (n q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : ε < (n : ℝ)-(q : ℝ)) (peak : baseline C C.output = (n : ℝ))
    (majorant : ∀ x P, score (inputWeights (matrixWires n 1) x) P ≤
      eval C (inputWeights (matrixWires n 1) x) C.output)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_calibrated_majorant n q (fun w => eval C w C.output) ε
      gap (eval_monotone C C.output) peak majorant approx) lower

end PEqualNP.ResolutionCover.Saturation
