import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace PEqualNP.Research.OddFiveBitThreshold

def rowCostScaled (x : ℤ) : ℤ := (x - 2)^2 * (5 - x)

/-- Evaluate the cubic at the five row weights, each between zero and five. -/
def score (a b c d e : Fin 6) : ℤ :=
  let x : ℤ := a.val
  let y : ℤ := b.val
  let z : ℤ := c.val
  let u : ℤ := d.val
  let v : ℤ := e.val
  let s₁ := x + y + z + u + v
  let s₂ := x^2 + y^2 + z^2 + u^2 + v^2
  5000 - 250 * (rowCostScaled x + rowCostScaled y + rowCostScaled z +
    rowCostScaled u + rowCostScaled v) + (10 - s₁) * (s₂ - 6 * s₁ + 30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem score_sign : ∀ a b c d e : Fin 6,
    if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 then 0 < score a b c d e
    else score a b c d e < 0 := by
  decide

theorem score_positive_iff (a b c d e : Fin 6) :
    0 < score a b c d e ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0
  · simpa [h] using score_sign a b c d e
  · have negative : score a b c d e < 0 := by simpa [h] using score_sign a b c d e
    simp [h, not_lt_of_gt negative]

end PEqualNP.Research.OddFiveBitThreshold

#print axioms PEqualNP.Research.OddFiveBitThreshold.score_sign
#print axioms PEqualNP.Research.OddFiveBitThreshold.score_positive_iff
