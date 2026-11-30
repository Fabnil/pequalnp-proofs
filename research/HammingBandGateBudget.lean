import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace PEqualNP.ResolutionCover.SliceComparator

/-- Upper bound for compiling a Hamming band of width d from g Boolean gates. -/
def bandGateBudget (n d g : ℕ) : ℕ :=
  (n+1)^d * ((n+2)^3 + 2*(g+d+2))

theorem bandGateBudget_base (n g : ℕ) :
    n*(n*(n-1)) + 2*(g+1) + 2*(n*(n-1)) + 2 ≤ bandGateBudget n 0 g := by
  have cubic : (n+2)*n*(n-1) ≤ (n+2)^3 := calc
    _ ≤ (n+2)*(n+2)*(n+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by ring
  simp only [bandGateBudget, pow_zero, one_mul, Nat.add_zero]
  calc
    _ = (n+2)*n*(n-1) + 2*(g+2) := by ring
    _ ≤ _ := Nat.add_le_add_right cubic _

theorem bandGateBudget_step (n d g : ℕ) :
    (n+1)*bandGateBudget n d (g+1) + 2*(g+1) + 2*((n+1)*n) + 2 ≤
      bandGateBudget (n+1) (d+1) g := by
  let a := (n+1)^(d+1)
  let b := (n+2)^(d+1)
  let c := 2*(g+d+3)
  let A := (n+2)^3+c
  let B := (n+3)^3+c
  have exponentGap : a+1 ≤ b :=
    Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero d))
  have core : A ≤ B := Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 3) c
  have cubic : 2*((n+1)*n) ≤ (n+3)^3 := calc
    _ ≤ (n+3)*((n+3)*(n+3)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring
  have extra : 2*(g+1) + 2*((n+1)*n) + 2 ≤ B := calc
    _ = 2*((n+1)*n) + 2*(g+2) := by ring
    _ ≤ _ := Nat.add_le_add cubic (by dsimp [c]; omega)
  have expand : (n+1)*bandGateBudget n d (g+1) = a*A := by
    simp only [bandGateBudget, a, A, c, pow_succ _ d]
    ring
  calc
    _ = a*A + (2*(g+1) + 2*((n+1)*n) + 2) := by rw [expand]; ac_rfl
    _ ≤ a*B+B := Nat.add_le_add (Nat.mul_le_mul_left _ core) extra
    _ = (a+1)*B := by ring
    _ ≤ b*B := Nat.mul_le_mul_right _ exponentGap
    _ = _ := by simp only [b, B, c, bandGateBudget]; ring

/-- A size lower bound of 2^t forces the width term to account for any
exponent beyond the logarithmic contribution k of the remaining budget. -/
theorem bandGateBudget_width_tradeoff {n d g p k t : ℕ}
    (lower : 2^t ≤ bandGateBudget n d g) (arity : n+1 ≤ 2^p)
    (overhead : (n+2)^3+2*(g+d+2) ≤ 2^k) : t ≤ p*d+k := by
  have upper : bandGateBudget n d g ≤ 2^(p*d+k) := calc
    _ ≤ (2^p)^d * 2^k := Nat.mul_le_mul (Nat.pow_le_pow_left arity d) overhead
    _ = _ := by rw [pow_add, pow_mul]
  by_contra h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_ge h))) (lower.trans upper)

end PEqualNP.ResolutionCover.SliceComparator
