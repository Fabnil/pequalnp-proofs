import CompressionModel

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit CutInputs child child_lt cutCoeff cutCoeff_nonneg)

variable {V : Type} {s : ℕ}

/-- The original raw support represented by one coordinate of an affine cut. -/
def cutInputSupport (C : Circuit V s) (u : CutInputs C) : Set V :=
  match u with
  | .inl i => {i}
  | .inr h => rawVariableSupport C h.val

private theorem input_cut_positive (C : Circuit V s) (g : Fin s) (i : V)
    (gate : C.gates g = .input i) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    u = .inl i := by
  classical
  rw [cutCoeff, gate] at positive
  change 0 < @ite ℝ (u = Sum.inl i) (Classical.propDecidable _) 1 0 at positive
  by_contra different
  simp [different] at positive

private theorem nonlinear_cut_positive (C : Circuit V s) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    ∃ h : ↥C.nonlinearGates, u = .inr h ∧ h.val = g := by
  rw [cutCoeff, gate] at positive
  cases u with
  | inl i =>
    change (0 : ℝ) < 0 at positive
    exact (lt_irrefl _ positive).elim
  | inr h =>
    change 0 < (if h.val = g then (1 : ℝ) else 0) at positive
    by_cases same : h.val = g
    · exact ⟨h, rfl, same⟩
    · simp [same] at positive

private theorem affine_cut_positive_child (C : Circuit V s) (g : Fin s)
    {bias : ℝ} {a : Fin g.val → ℝ} {nn : ∀ j, 0 ≤ a j}
    (gate : C.gates g = .affine bias a nn) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    ∃ j : Fin g.val, 0 < a j ∧ 0 < cutCoeff C (child g j) u := by
  rw [cutCoeff, gate] at positive
  have sumPositive : 0 < ∑ j : Fin g.val, a j * cutCoeff C (child g j) u := positive
  obtain ⟨j, _, termPositive⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ => mul_nonneg (nn j) (cutCoeff_nonneg C (child g j) u))).mp sumPositive
  exact ⟨j, pos_of_mul_pos_left termPositive (cutCoeff_nonneg C (child g j) u),
    pos_of_mul_pos_right termPositive (nn j)⟩

theorem cutInputSupport_subset (C : Circuit V s) (g : Fin s) (u : CutInputs C)
    (positive : 0 < cutCoeff C g u) : cutInputSupport C u ⊆ rawVariableSupport C g := by
  cases gate : C.gates g with
  | input i =>
    rw [input_cut_positive C g i gate u positive, rawVariableSupport, gate]
    exact Set.Subset.rfl
  | affine bias a nn =>
    obtain ⟨j, active, childPositive⟩ := affine_cut_positive_child C g gate u positive
    intro v member
    rw [rawVariableSupport, gate]
    exact ⟨j, active, cutInputSupport_subset C (child g j) u childPositive member⟩
  | nonlinear f mono l r =>
    obtain ⟨h, rfl, same⟩ := nonlinear_cut_positive C g gate u positive
    change rawVariableSupport C h.val ⊆ rawVariableSupport C g
    rw [same]
termination_by g.val
decreasing_by exact child_lt _ _

/-- At an affine cut of a raw-disjoint circuit, distinct positive coordinates
represent disjoint raw variable sets even after compression. -/
theorem cutInputSupport_disjoint (C : Circuit V s) (hDisjoint : RawAffineDisjoint C)
    (g : Fin s) (u v : CutInputs C) (ne : u ≠ v) (posU : 0 < cutCoeff C g u)
    (posV : 0 < cutCoeff C g v) : Disjoint (cutInputSupport C u) (cutInputSupport C v) := by
  cases gate : C.gates g with
  | input i =>
    exact (ne ((input_cut_positive C g i gate u posU).trans (input_cut_positive C g i gate v posV).symm)).elim
  | nonlinear f mono l r =>
    obtain ⟨h, hu, hg⟩ := nonlinear_cut_positive C g gate u posU
    obtain ⟨k, kv, kg⟩ := nonlinear_cut_positive C g gate v posV
    have same : h = k := Subtype.ext (hg.trans kg.symm)
    exact (ne (hu.trans ((congrArg Sum.inr same).trans kv.symm))).elim
  | affine bias a nn =>
    obtain ⟨i, ai, pi⟩ := affine_cut_positive_child C g gate u posU
    obtain ⟨j, aj, pj⟩ := affine_cut_positive_child C g gate v posV
    by_cases same : i = j
    · subst j
      exact cutInputSupport_disjoint C hDisjoint (child g i) u v ne pi pj
    · exact Disjoint.mono (cutInputSupport_subset C (child g i) u pi)
        (cutInputSupport_subset C (child g j) v pj) (hDisjoint g bias a nn gate i j same ai aj)
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.Assignment
