import FixedRowsScore

namespace PEqualNP.ResolutionCover.BalancedDag

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

variable {m s : ℕ} {B : Finset Triple}

noncomputable def modeSum (row : (Fin m × Bool × Fin s) ≃ ↥B)
    (w : ↥B → ℝ) (i : Fin m) (b : Bool) : ℝ :=
  ∑ j, w (row (i, b, j))

noncomputable def modeMaximum (row : (Fin m × Bool × Fin s) ≃ ↥B) (w : ↥B → ℝ) : ℝ :=
  ∑ i, max (modeSum row w i false) (modeSum row w i true)

theorem weightedScore_of_mode (row : (Fin m × Bool × Fin s) ≃ ↥B) (w : ↥B → ℝ)
    (flags : ↥B → Bool) (mode : Fin m → Bool)
    (chosen : ∀ p, flags (row p) = (p.2.1 == mode p.1)) :
    weightedScore w (point flags) = ∑ i, modeSum row w i (mode i) := by
  classical
  calc
    weightedScore w (point flags) =
        ∑ p : Fin m × Bool × Fin s, w (row p) * point flags (row p) :=
      (Equiv.sum_comp row (fun t => w t * point flags t)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (mode i)]
      · simp [modeSum, point, chosen]
      · intro b _ different
        simp [point, chosen, different]
      · simp

/-- Since every independent choice of the blocks is feasible, maximizing the
weight of each block gives an exact maximum-weight cover. -/
theorem modeMaximum_optimal (row : (Fin m × Bool × Fin s) ≃ ↥B)
    (modes : ∀ flags, Satisfies flags (perfectCNF B) ↔
      ∃ mode : Fin m → Bool, ∀ p, flags (row p) = (p.2.1 == mode p.1))
    (w : ↥B → ℝ) :
    (∀ flags, Satisfies flags (perfectCNF B) → weightedScore w (point flags) ≤ modeMaximum row w) ∧
      ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore w (point flags) = modeMaximum row w := by
  classical
  constructor
  · intro flags fit
    obtain ⟨mode, chosen⟩ := (modes flags).mp fit
    rw [weightedScore_of_mode row w flags mode chosen]
    refine Finset.sum_le_sum fun i _ => ?_
    cases hi : mode i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · let mode (i : Fin m) := if modeSum row w i false ≤ modeSum row w i true then true else false
    let flags (t : ↥B) := (row.symm t).2.1 == mode (row.symm t).1
    have chosen (p) : flags (row p) = (p.2.1 == mode p.1) := by simp [flags]
    refine ⟨flags, (modes flags).mpr ⟨mode,chosen⟩, ?_⟩
    rw [weightedScore_of_mode row w flags mode chosen]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases better : modeSum row w i false ≤ modeSum row w i true
    · simp [mode, better]
    · simp [mode, better, max_eq_left (le_of_not_ge better)]

end PEqualNP.ResolutionCover.BalancedDag
