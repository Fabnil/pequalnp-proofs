import DensityLower

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort switch_exists)
open Assignment (Input specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_maxOnly specializeAffine_nonlinearGates)
open AffineMonotone (Circuit MaxOnly eval)
open Saturation (AssignmentLower permSaturators)

variable {h z s : ℕ}

/-- Evaluation on the marked weights of the board, with all other weights zero. -/
noncomputable def onAssignmentWeights (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (F : (↥(assignmentBoard hz K n) → ℝ) → ℝ) (w : Input n 1 → ℝ) : ℝ :=
  F (fun v => (assignmentProjection hz K n v).elim id w)

/-- Density can be measured entirely on the binary inputs supported on
distinct marked triples. The synthesis of the board is independent of the circuit. -/
theorem assignment_board_dense_saturation_maxima_lower (hz : 0 < z) (K : Switch h z)
    (n q L b : ℕ) (C : Circuit ↥(assignmentBoard hz K n) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ))
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) (fun w => eval C w C.output) ε)
    (density : n.factorial ≤ b*(permSaturators n
      (onAssignmentWeights hz K n (fun w => eval C w C.output))).card)
    (lower : AssignmentLower n q L) :
    let k := b*(Nat.log 2 n.factorial+1)
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  let σ := assignmentProjection hz K n
  let D := specializeAffine C σ
  have same : (fun w => eval D w D.output) =
      onAssignmentWeights hz K n (fun w => eval C w C.output) := by
    funext w
    simpa only [D, specializeAffine_output, onAssignmentWeights] using
      specializeAffine_eval C σ w C.output
  have approxD : Assignment.Approximates n 1 (fun w => eval D w D.output) ε := by
    rw [same]
    exact assignment_approximates_of_board hz K n (fun w => eval C w C.output) ε approx
  have answer := Saturation.dense_saturation_approx_assignment_lower_bound q L b D
    (specializeAffine_maxOnly C σ maxOnly) ε gap approxD (by rwa [same]) lower
  simpa only [D, specializeAffine_nonlinearGates] using answer

/-- For every fixed incidence girth, the partial-saturation lower bound
applies to a quadratic-size family of degree-three perfect 3DM boards. -/
theorem degree_three_dense_saturation_family (h n q L : ℕ) (hTwo : 2 ≤ h)
    (lower : AssignmentLower n q L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (z : ℕ) (hz : 0 < z) (K : Switch h z),
      let B := assignmentBoard hz K n
      B.card ≤ (48*2^h+1)*n^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      Nonempty (AssignmentCover hz K n) ∧
      ∀ (s b : ℕ) (C : Circuit ↥B s) (ε : ℝ), MaxOnly C →
        2*ε < (n : ℝ)-(q : ℝ) → BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
        n.factorial ≤ b*(permSaturators n
          (onAssignmentWeights hz K n (fun w => eval C w C.output))).card →
        let k := b*(Nat.log 2 n.factorial+1)
        L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : (assignmentBoard hz K n).card ≤ (48*2^h+1)*n^2 := by
    rw [card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨z, hz, K, size, girth, degree,
    ⟨(assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))⟩,
    fun _ b C ε maxOnly gap approx density =>
      assignment_board_dense_saturation_maxima_lower hz K n q L b C maxOnly ε gap approx density lower⟩

end PEqualNP.ResolutionCover.SparseAssignment
