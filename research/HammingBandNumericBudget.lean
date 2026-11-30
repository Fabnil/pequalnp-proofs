import HammingBandGateBudget

namespace PEqualNP.ResolutionCover.SliceComparator

/-- Gate budget for summing M compiled Hamming-band threshold tests. -/
def bandNumericGateBudget (n d g M : ℕ) : ℕ :=
  n+3+M*(2*bandGateBudget n d g+1)

theorem bandNumericGateBudget_le_factor (n d g M : ℕ) :
    bandNumericGateBudget n d g M ≤
      (n+1)^d * (n+3+M*(2*((n+2)^3+2*(g+d+2))+1)) := by
  let A := (n+1)^d
  let B := (n+2)^3+2*(g+d+2)
  have one : 1 ≤ A := by
    simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ n+1 by omega) d
  have extra : n+3+M ≤ A*(n+3+M) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n+3+M) one
  change n+3+M*(2*(A*B)+1) ≤ A*(n+3+M*(2*B+1))
  calc
    _ = A*(2*M*B)+(n+3+M) := by ring
    _ ≤ A*(2*M*B)+A*(n+3+M) := Nat.add_le_add_left extra _
    _ = _ := by ring

/-- The width accounts for the exponent beyond the remaining numeric cost. -/
theorem bandNumericGateBudget_width_tradeoff {n d g M p k t : ℕ}
    (lower : 2^t ≤ bandNumericGateBudget n d g M) (arity : n+1 ≤ 2^p)
    (overhead : n+3+M*(2*((n+2)^3+2*(g+d+2))+1) ≤ 2^k) : t ≤ p*d+k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2^t ≤ bandNumericGateBudget n d g M := lower
    _ ≤ (n+1)^d * (n+3+M*(2*((n+2)^3+2*(g+d+2))+1)) :=
      bandNumericGateBudget_le_factor n d g M
    _ ≤ (2^p)^d * 2^k := Nat.mul_le_mul (Nat.pow_le_pow_left arity d) overhead
    _ = 2^(p*d+k) := by rw [pow_add, pow_mul]

end PEqualNP.ResolutionCover.SliceComparator
