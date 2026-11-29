import ScaledMaxPlusTernaryMatching

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The sum of absolute coordinate differences. -/
noncomputable def l1Distance (x y : V → ℝ) : ℝ := ∑ i : V, |x i - y i|

theorem l1Distance_comm (x y : V → ℝ) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

end PEqualNP.ResolutionCover.Polytope
