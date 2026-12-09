import Mathlib

namespace PEqualNP.Research.OddPathCylinder

/-- The alternating sum of adjacent pairs keeps only the endpoints. -/
theorem alternating_adjacent_sum (v : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (v j + v (j + 1))) =
      v 0 - (-1 : ℤ) ^ n * v n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-- For an odd path, the two endpoint indicators have the same sign. -/
theorem alternating_edge_indicators
    {α : Type*} [DecidableEq α]
    (v : ℕ → α) (x : α) (n : ℕ) (odd : Odd n) :
    (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
      ((if x = v j then 1 else 0) + (if x = v (j + 1) then 1 else 0))) =
      (if x = v 0 then 1 else 0) + (if x = v n then 1 else 0) := by
  let value : ℕ → ℤ := fun j => if x = v j then 1 else 0
  change (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (value j + value (j + 1))) =
    value 0 + value n
  have sign : (-1 : ℤ) ^ n = -1 := by
    obtain ⟨q, hq⟩ := odd
    rw [hq, pow_add, pow_mul]
    norm_num
  rw [alternating_adjacent_sum, sign]
  ring

/-- Fixing every coordinate except the flipped one specifies an edge. -/
theorem agrees_off_flip_iff
    {ι : Type*} [DecidableEq ι]
    (x v : ι → Bool) (i : ι) :
    (∀ j, j ≠ i → x j = v j) ↔
      x = v ∨ x = Function.update v i (!v i) := by
  constructor
  · intro agrees
    by_cases same : x i = v i
    · left
      funext j
      by_cases hi : j = i
      · simpa [hi] using same
      · exact agrees j hi
    · right
      funext j
      by_cases hi : j = i
      · subst j
        rw [Function.update_self]
        cases hx : x i <;> cases hv : v i <;> simp_all
      · rw [Function.update_of_ne hi]
        exact agrees j hi
  · rintro (rfl | rfl) j different
    · rfl
    · exact Function.update_of_ne different _ _

end PEqualNP.Research.OddPathCylinder

#print axioms PEqualNP.Research.OddPathCylinder.alternating_adjacent_sum
#print axioms PEqualNP.Research.OddPathCylinder.alternating_edge_indicators
#print axioms PEqualNP.Research.OddPathCylinder.agrees_off_flip_iff
