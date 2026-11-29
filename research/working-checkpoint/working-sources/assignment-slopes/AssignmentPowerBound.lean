import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace PEqualNP.ResolutionCover.Assignment

/-- At dimension `4 * 2 ^ k`, the permutation count forces the explicit budget below. -/
theorem power_assignment_budget (k a : ℕ)
    (count : (4 * 2 ^ k).factorial ≤
      2 ^ a * (2 ^ (4 * 2 ^ k) * ((4 * 2 ^ k) + 1) ^ (2 * 2 ^ k))) :
    (k - 10) * 2 ^ k ≤ a := by
  let m : ℕ := 2 ^ k
  have mPos : 0 < m := Nat.pow_pos (by decide)
  change (4 * m).factorial ≤ 2 ^ a * (2 ^ (4 * m) * (4 * m + 1) ^ (2 * m)) at count
  change (k - 10) * m ≤ a
  have factorialLower : m ^ (3 * m) ≤ (4 * m).factorial := by
    calc
      _ ≤ m.factorial * (m + 1) ^ (3 * m) := by
        have positive : 1 ≤ m.factorial := Nat.factorial_pos m
        simpa only [one_mul] using Nat.mul_le_mul positive
          (Nat.pow_le_pow_left (Nat.le_succ m) (3 * m))
      _ ≤ (m + 3 * m).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by
        congr 1
        omega
  have base : 4 * m + 1 ≤ (2 : ℕ) ^ (k + 3) := by
    calc
      _ ≤ 8 * m := by omega
      _ = _ := by simp [m, pow_add, Nat.mul_comm]
  have powers : (2 : ℕ) ^ (k * (3 * m)) ≤ 2 ^ (a + (2 * k + 10) * m) := by
    calc
      _ = m ^ (3 * m) := by rw [pow_mul]
      _ ≤ (4 * m).factorial := factorialLower
      _ ≤ 2 ^ a * (2 ^ (4 * m) * (4 * m + 1) ^ (2 * m)) := count
      _ ≤ 2 ^ a * (2 ^ (4 * m) * (2 ^ (k + 3)) ^ (2 * m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _))
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp powers
  have leftExponent : k * (3 * m) = 3 * (k * m) := by ring
  have rightExponent : (2 * k + 10) * m = 2 * (k * m) + 10 * m := by ring
  rw [leftExponent, rightExponent] at exponents
  rw [Nat.sub_mul]
  omega

end PEqualNP.ResolutionCover.Assignment
