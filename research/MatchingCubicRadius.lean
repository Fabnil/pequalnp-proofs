import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Ring

namespace PEqualNP.ResolutionCover.RationalSimulation

/-- The source bound for the cubic matching family fits the radius budget. -/
theorem matching_cubic_source_fits (r : ℕ) (hr : 100 ≤ r) :
    3234*(2*r^3)^2 ≤ 3^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have step : 6*(r+1) ≤ 7*r := by omega
    have growth : (r+1)^6 ≤ 3*r^6 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (6 : ℕ)^6 by decide)
      calc
        _ = (6*(r+1))^6 := by rw [mul_pow]
        _ ≤ (7*r)^6 := Nat.pow_le_pow_left step 6
        _ = 7^6*r^6 := by rw [mul_pow]
        _ ≤ (6^6*3)*r^6 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := Nat.mul_assoc _ _ _
    calc
      _ = 12936*(r+1)^6 := by ring
      _ ≤ 12936*(3*r^6) := Nat.mul_le_mul_left _ growth
      _ = (3234*(2*r^3)^2)*3 := by ring
      _ ≤ 3^r*3 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

end PEqualNP.ResolutionCover.RationalSimulation
