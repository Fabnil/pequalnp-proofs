import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PnpResearch

/-- A one-unit saving per disjoint copy eventually outweighs a square-root error. -/
theorem sqrtDeficitAmplification (k v : ℕ) :
    ∃ t : ℕ, 0 < t ∧ k * (t * v + 1).sqrt < t := by
  let t := (k + 1)^2 * (v + 1)
  let bound := (k + 1) * (v + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 < bound := by dsimp [bound]; positivity
  have square : bound^2 = t * v + t := by dsimp [bound, t]; ring
  have squareLe : t * v + 1 ≤ bound^2 := by rw [square]; omega
  have squareLt : bound^2 < (bound + 1)^2 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have hSqrt : (t * v + 1).sqrt ≤ bound :=
    Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (squareLe.trans_lt squareLt))
  refine ⟨t, ht, (Nat.mul_le_mul_left k hSqrt).trans_lt ?_⟩
  calc
    k * bound < (k + 1) * bound := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hb
    _ = t := by dsimp [bound, t]; ring

end PnpResearch
