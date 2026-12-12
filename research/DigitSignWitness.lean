import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.DigitSignWitness

variable {ι : Type*} [Fintype ι]

/-- The sum obtained by removing the `j` lowest binary digits from each summand.
Integer division rounds down because the divisor is positive. -/
def truncatedSum (a : ι → ℤ) (j : ℕ) : ℤ :=
  ∑ i, a i / (2 : ℤ) ^ j

theorem mul_truncatedSum_le (a : ι → ℤ) (j : ℕ) :
    (2 : ℤ) ^ j * truncatedSum a j ≤ ∑ i, a i := by
  rw [truncatedSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have hpow : (2 : ℤ) ^ j ≠ 0 := by positivity
    have hrem := Int.emod_nonneg (a i) hpow
    have hdiv := Int.mul_ediv_add_emod (a i) ((2 : ℤ) ^ j)
    omega

theorem truncatedSum_le_twice_succ_add_card (a : ι → ℤ) (j : ℕ) :
    truncatedSum a j ≤ 2 * truncatedSum a (j + 1) + (Fintype.card ι : ℤ) := by
  calc
    truncatedSum a j ≤ ∑ i, (2 * (a i / (2 : ℤ) ^ (j + 1)) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hdiv : a i / (2 : ℤ) ^ j / 2 = a i / (2 : ℤ) ^ (j + 1) := by
        rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
      have hbit := Int.emod_lt_of_pos (a i / (2 : ℤ) ^ j) (by decide : 0 < (2 : ℤ))
      have hstep := Int.mul_ediv_add_emod (a i / (2 : ℤ) ^ j) 2
      rw [hdiv] at hstep
      omega
    _ = 2 * truncatedSum a (j + 1) + (Fintype.card ι : ℤ) := by
      simp [truncatedSum, Finset.sum_add_distrib, Finset.mul_sum]

/-- A positive sum has a positive binary prefix sum at most the number of summands.
The witness is the number of discarded digits and the claimed small sum. -/
theorem sum_pos_iff_exists_small_truncation (a : ι → ℤ) (L : ℕ)
    (hL : ∀ i, a i < (2 : ℤ) ^ L) :
    (0 < ∑ i, a i) ↔
      ∃ j < L, 0 < truncatedSum a j ∧ truncatedSum a j ≤ (Fintype.card ι : ℤ) := by
  constructor
  · intro hpositive
    have hlast : truncatedSum a L ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have hi : a i / (2 : ℤ) ^ L < 1 := by
        rw [Int.ediv_lt_iff_lt_mul (by positivity), one_mul]
        exact hL i
      omega
    have hstop : ∃ j, truncatedSum a j ≤ 0 := ⟨L, hlast⟩
    let z := Nat.find hstop
    have hzL : z ≤ L := Nat.find_min' hstop hlast
    have hzstop : truncatedSum a z ≤ 0 := Nat.find_spec hstop
    have hz : 0 < z := by
      by_contra! hn
      have hz0 : z = 0 := by omega
      rw [hz0] at hzstop
      exact (not_le_of_gt hpositive) (by simpa [truncatedSum] using hzstop)
    have hpred : z - 1 < z := by omega
    have hpos : 0 < truncatedSum a (z - 1) := lt_of_not_ge (Nat.find_min hstop hpred)
    have hsucc : z - 1 + 1 = z := by omega
    have hsmall := truncatedSum_le_twice_succ_add_card a (z - 1)
    rw [hsucc] at hsmall
    exact ⟨z - 1, by omega, hpos, by omega⟩
  · rintro ⟨j, _, hj, _⟩
    have hpow : 0 < (2 : ℤ) ^ j := by positivity
    exact (mul_pos hpow hj).trans_le (mul_truncatedSum_le a j)

/-- The small positive prefix can be verified by an equality of rounded sums. -/
theorem sum_pos_iff_exists_digit_sum (a : ι → ℤ) (L : ℕ)
    (hL : ∀ i, a i < (2 : ℤ) ^ L) :
    (0 < ∑ i, a i) ↔
      ∃ j < L, ∃ u : ℤ, 0 < u ∧ u ≤ (Fintype.card ι : ℤ) ∧
        (∑ i, a i / (2 : ℤ) ^ j) = u := by
  rw [sum_pos_iff_exists_small_truncation a L hL]
  constructor
  · rintro ⟨j, bound, positive, small⟩
    exact ⟨j, bound, truncatedSum a j, positive, small, rfl⟩
  · rintro ⟨j, bound, u, positive, small, equality⟩
    change truncatedSum a j = u at equality
    rw [← equality] at positive small
    exact ⟨j, bound, positive, small⟩

end PEqualNP.Research.DigitSignWitness

#print axioms PEqualNP.Research.DigitSignWitness.mul_truncatedSum_le
#print axioms PEqualNP.Research.DigitSignWitness.truncatedSum_le_twice_succ_add_card
#print axioms PEqualNP.Research.DigitSignWitness.sum_pos_iff_exists_small_truncation
#print axioms PEqualNP.Research.DigitSignWitness.sum_pos_iff_exists_digit_sum
