import Mathlib

namespace WeightedClauseBalance

open scoped BigOperators

/-- If the nonnegative clause weights balance the incidence matrix, every
clause with positive weight is tight at a satisfying spin assignment. -/
theorem tight_of_balance {V E : Type*} [Fintype V] [Fintype E]
    (incidence : V → E → ℚ) (weight : E → ℚ) (spin : V → ℚ)
    (hWeight : ∀ e, 0 ≤ weight e)
    (hSat : ∀ e, 0 ≤ ∑ v, incidence v e * spin v)
    (hBalance : ∀ v, ∑ e, incidence v e * weight e = 0)
    (e : E) (hPositive : 0 < weight e) :
    (∑ v, incidence v e * spin v) = 0 := by
  let value (i : E) : ℚ := ∑ v, incidence v i * spin v
  have hSum : ∑ i, weight i * value i = 0 := calc
    ∑ i, weight i * value i =
        ∑ i, ∑ v, weight i * (incidence v i * spin v) := by
          simp only [value, Finset.mul_sum]
    _ = ∑ v, ∑ i, weight i * (incidence v i * spin v) := Finset.sum_comm
    _ = ∑ v, spin v * (∑ i, incidence v i * weight i) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 0 := by simp [hBalance]
  have hProducts : ∀ i ∈ (Finset.univ : Finset E), weight i * value i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hWeight i) (hSat i))).mp hSum
  exact (mul_eq_zero.mp (hProducts e (Finset.mem_univ e))).resolve_left (ne_of_gt hPositive)

end WeightedClauseBalance

#print axioms WeightedClauseBalance.tight_of_balance
