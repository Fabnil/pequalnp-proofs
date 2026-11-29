import SparseDisjointAssignment
import SaturationAssignmentLower

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort switch_exists)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (perfectCNF incident)
open Assignment (Input specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_maxOnly specializeAffine_nonlinearGates)
open AffineMonotone (Circuit MaxOnly eval)

variable {h z s : ℕ}

/-- Exact binary optimization on the switch board inherits the assignment lower bound. -/
theorem assignment_board_exact_maxima_lower (hz : 0 < z) (K : Switch h z)
    (n q L : ℕ) (gap : q < n) (C : Circuit ↥(assignmentBoard hz K n) s)
    (maxOnly : MaxOnly C)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) (fun w => eval C w C.output) 0)
    (lower : Saturation.AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  let σ := assignmentProjection hz K n
  let D := specializeAffine C σ
  have same (w : Input n 1 → ℝ) :
      eval D w D.output = eval C (fun v => (σ v).elim id w) C.output := by
    simpa only [D, specializeAffine_output] using specializeAffine_eval C σ w C.output
  have exactD : Assignment.Approximates n 1 (fun w => eval D w D.output) 0 := by
    rw [funext same]
    exact assignment_approximates_of_board hz K n (fun w => eval C w C.output) 0 approx
  have bound := Saturation.exact_assignment_lower_bound n q L gap D
    (specializeAffine_maxOnly C σ maxOnly) exactD lower
  simpa only [D, specializeAffine_nonlinearGates] using bound

private theorem assignment_board_satisfiable (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    Satisfiable (perfectCNF (assignmentBoard hz K n)) := by
  classical
  let B := assignmentBoard hz K n
  let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
  apply (PerfectCover.perfectCNF_satisfiable_iff B).mpr
  refine ⟨W.val, W.property.1, ?_⟩
  intro i j
  by_cases found : incident B (i,j)
  · rw [ite_eq_left found]
    obtain ⟨t, member, label⟩ := found
    have range := (assignment_board_geometry hz K n).2.2.1 t member i
    change t i = j at label
    have upper : j < n+3*z*(n*n) := label ▸ range
    have active := (fullMenu_isActive i j).mpr upper
    have same : degreeFiber W.val i j =
        @Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _) W.val := by
      ext t
      simp only [degreeFiber, Finset.mem_filter]
    rw [same]
    simpa only [ite_eq_left active] using W.property.2 i j
  · rw [ite_eq_right found]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    obtain ⟨inCover, label⟩ := mem_degreeFiber.mp member
    exact found ⟨t, W.property.1 inCover, label⟩

/-- For fixed incidence girth, the lower bound transfers to satisfiable
degree-three boards with quadratically many triples. -/
theorem degree_three_exact_saturation_family (h n q L : ℕ) (hTwo : 2 ≤ h)
    (gap : q < n) (lower : Saturation.AssignmentLower n q L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple,
      B.card ≤ (48*2^h+1)*n^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C →
        BinaryWeights.Approximates B (fun w => eval C w C.output) 0 →
        L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  let B := assignmentBoard hz K n
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : B.card ≤ (48*2^h+1)*n^2 := by
    rw [show B.card = (6*z+1)*(n*n) from card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨B, size, girth, degree, assignment_board_satisfiable hz K n, fun _ C maxOnly approx =>
    assignment_board_exact_maxima_lower hz K n q L gap C maxOnly approx lower⟩

end PEqualNP.ResolutionCover.SparseAssignment
