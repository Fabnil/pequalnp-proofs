import FixedImageCount

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

private theorem smallSets_card_sum_choose (n t : ℕ) :
    (smallSets n t).card = ∑ k ∈ Finset.range (t + 1), n.choose k := by
  have intoRange : ((smallSets n t : Finset (Finset (Fin n))) : Set (Finset (Fin n))).MapsTo
      Finset.card (Finset.range (t + 1) : Set ℕ) := by
    intro U hU
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_smallSets.mp hU))
  rw [Finset.card_eq_sum_card_fiberwise intoRange]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have fiber : (smallSets n t).filter (fun U => U.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext U
    simp only [Finset.mem_filter, mem_smallSets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [fiber, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem smallSets_card_weighted (n t : ℕ) (ht : t ≤ n) :
    (smallSets n t).card * 128 ^ (n - t) ≤ 129 ^ n := by
  calc
    _ = ∑ k ∈ Finset.range (t + 1), n.choose k * 128 ^ (n - t) := by
      rw [smallSets_card_sum_choose, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (t + 1), 128 ^ (n - k) * n.choose k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Nat.mul_comm (n.choose k)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hkt n))
    _ ≤ ∑ k ∈ Finset.range (n + 1), 128 ^ (n - k) * n.choose k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ ht)) (fun _ _ _ => Nat.zero_le _)
    _ = 129 ^ n := by
      simpa only [one_pow, one_mul, Nat.cast_id, Nat.reduceAdd] using (add_pow (1 : ℕ) 128 n).symm

/-- A binomial bound for sparse subsets of a board of size `512*t`. -/
theorem smallSets_card_512 (t r : ℕ) (radius : r ≤ 512 * t) :
    (smallSets (512 * t) r).card ≤ 2 ^ (8 * t + 7 * r) := by
  have base : (129 : ℕ) ^ 64 ≤ 2 * 128 ^ 64 := by norm_num
  have powers : (129 : ℕ) ^ (512 * t) ≤ 2 ^ (8 * t) * 128 ^ (512 * t) := by
    have exponent : 64 * (8 * t) = 512 * t := by omega
    simpa only [mul_pow, ← pow_mul, exponent] using Nat.pow_le_pow_left base (8 * t)
  have split : (128 : ℕ) ^ (512 * t) = 128 ^ r * 128 ^ (512 * t - r) := by
    rw [← pow_add]
    congr 1
    omega
  have weighted : (smallSets (512 * t) r).card * 128 ^ (512 * t - r) ≤
      2 ^ (8 * t + 7 * r) * 128 ^ (512 * t - r) := calc
    _ ≤ 129 ^ (512 * t) := smallSets_card_weighted (512 * t) r radius
    _ ≤ 2 ^ (8 * t) * 128 ^ (512 * t) := powers
    _ = _ := by
      have scale : (128 : ℕ) ^ r = 2 ^ (7 * r) := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
      rw [split, ← Nat.mul_assoc, scale, ← pow_add]
  exact Nat.le_of_mul_le_mul_right weighted (by positivity)

end PEqualNP.ResolutionCover.Assignment
