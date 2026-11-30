import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace PEqualNP.ResolutionCover.RationalSimulation

/-- The matching source fits the girth radius with a quintic row bound. -/
theorem exists_polynomial_matching_radius (n : ℕ) (pos : 0 < n) :
    ∃ r : ℕ, 24 ≤ r ∧ 3234*n^2 ≤ 3^r ∧ 720*12^r ≤ (720*12^24)*n^5 := by
  let l := Nat.log 3 n
  have lower : 3^l ≤ n := Nat.pow_log_le_self 3 (ne_of_gt pos)
  have upper : n < 3^(l+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  refine ⟨24+2*l, by omega, ?_, ?_⟩
  · calc
      _ ≤ 3234*(3^(l+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper.le 2)
      _ = (3234*3^2)*(3^l)^2 := by rw [pow_succ (3 : ℕ) l, mul_pow]; ring
      _ ≤ 3^24*(3^l)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_add (3 : ℕ) 24, Nat.mul_comm 2 l, pow_mul (3 : ℕ) l]
  · calc
      _ = (720*12^24)*144^l := by
        rw [pow_add (12 : ℕ) 24, pow_mul (12 : ℕ) 2, show (12 : ℕ)^2 = 144 by decide, mul_assoc]
      _ ≤ (720*12^24)*(3^5)^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) l)
      _ = (720*12^24)*(3^l)^5 := by rw [← pow_mul (3 : ℕ) 5 l, ← pow_mul (3 : ℕ) l 5, Nat.mul_comm 5 l]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 5)

end PEqualNP.ResolutionCover.RationalSimulation
