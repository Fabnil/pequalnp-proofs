import Mathlib

namespace PEqualNP.Research.QuadraticMomentTrade

/-- Reflect a four-sample column while fixing its constant component. -/
noncomputable def reflect (column : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (∑ j, column j) / 2 - column i

theorem reflect_preserves_sum (column : Fin 4 → ℝ) :
    (∑ i, reflect column i) = ∑ i, column i := by
  simp only [reflect, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ring

theorem reflect_preserves_dot (first second : Fin 4 → ℝ) :
    (∑ i, reflect first i * reflect second i) = ∑ i, first i * second i := by
  simp only [reflect, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ring

def bitValue (b : Bool) : ℝ := if b then 1 else 0

def samples (x u v : Bool) : Fin 4 → ℝ :=
  ![bitValue x, bitValue (xor x u), bitValue (xor x v), bitValue (xor (xor x u) v)]

/-- The reflection of an even-parity Boolean column is Boolean. -/
theorem reflected_parallelogram_is_boolean (x u v : Bool) (i : Fin 4) :
    reflect (samples x u v) i = 0 ∨ reflect (samples x u v) i = 1 := by
  cases x <;> cases u <;> cases v <;> fin_cases i <;>
    norm_num [reflect, samples, bitValue, Fin.sum_univ_succ, xor]

/-- The first transformed entry is zero exactly at the coordinatewise OR
of the two increments. -/
theorem reflected_origin_is_zero (x u v : Bool) :
    reflect (samples x u v) 0 = 0 ↔ x = (u || v) := by
  cases x <;> cases u <;> cases v <;>
    norm_num [reflect, samples, bitValue, Fin.sum_univ_succ, xor]

end PEqualNP.Research.QuadraticMomentTrade

#print axioms PEqualNP.Research.QuadraticMomentTrade.reflect_preserves_sum
#print axioms PEqualNP.Research.QuadraticMomentTrade.reflect_preserves_dot
#print axioms PEqualNP.Research.QuadraticMomentTrade.reflected_parallelogram_is_boolean
#print axioms PEqualNP.Research.QuadraticMomentTrade.reflected_origin_is_zero
