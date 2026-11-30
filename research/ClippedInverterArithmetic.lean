import BoundedComplementPrecision

namespace PEqualNP.ResolutionCover.BoundedComplement

open scoped BigOperators

/-- A fixed monotone clamp used to extract one binary quotient. -/
def unitClamp (x : ℝ) : ℝ := min 1 (max 0 x)

theorem unitClamp_monotone : Monotone unitClamp :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem unitClamp_of_nonpos {z : ℝ} (h : z ≤ 0) : unitClamp z = 0 := by
  unfold unitClamp
  rw [max_eq_left h, min_eq_right (by norm_num)]

theorem unitClamp_of_one_le {z : ℝ} (h : 1 ≤ z) : unitClamp z = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

/-- If the quotient is binary, an affine shift followed by a fixed
clamp extracts it exactly from the integer remainder. -/
theorem unitClamp_quotient_on_nat (R p : ℕ) (positive : 0 < p) (within : R < 2*p) :
    unitClamp ((R:ℝ)-(p:ℝ)+1) = ((R/p:ℕ):ℝ) := by
  by_cases low : R < p
  · have nextLe : R+1 ≤ p := Nat.succ_le_of_lt low
    have realLe : (R:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast nextLe
    rw [Nat.div_eq_of_lt low, Nat.cast_zero]
    exact unitClamp_of_nonpos (by linarith only [realLe])
  · have high : p ≤ R := le_of_not_gt low
    have realLe : (p:ℝ) ≤ (R:ℝ) := by exact_mod_cast high
    have qPos : 1 ≤ R/p :=
      (Nat.le_div_iff_mul_le positive).mpr (by simpa only [Nat.one_mul] using high)
    have qSmall : R/p < 2 := (Nat.div_lt_iff_lt_mul positive).mpr within
    have qOne : R/p = 1 := by omega
    rw [qOne, Nat.cast_one]
    exact unitClamp_of_one_le (by linarith only [realLe])

theorem clipped_quotient_remainder (R p : ℕ) (positive : 0 < p) (within : R < 2*p) :
    let neg := 1-unitClamp ((R:ℝ)-(p:ℝ)+1)
    (R:ℝ)+(p:ℝ)*neg-(p:ℝ) = ((R%p:ℕ):ℝ) := by
  dsimp only
  rw [unitClamp_quotient_on_nat R p positive within]
  simpa only [Nat.cast_one, one_mul, upperDigit_on_nat, div_one] using
    upperDigit_remainder 1 p R (by decide)

/-- Once the complement of the rank is available, every input's complement
is a positive affine form in that rank and the other inputs. -/
theorem complemented_rank_reads_dual {n : ℕ} (x : Fin n → ℝ) (K U : ℝ)
    (rank : U = K-∑ j, x j) (i : Fin n) :
    (1-K)+U+∑ j ∈ Finset.univ.erase i, x j = 1-x i := by
  have split := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  rw [rank]
  linarith only [split]

/-- Two prefix and suffix scans suffice for every sum that omits one input. -/
theorem sum_erase_eq_prefix_add_suffix {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, x j) =
      (∑ j : Fin n with j.val < i.val, x j) +
      ∑ j : Fin n with i.val < j.val, x j := by
  let earlier := (Finset.univ : Finset (Fin n)).filter (fun j => j.val < i.val)
  let later := (Finset.univ : Finset (Fin n)).filter (fun j => i.val < j.val)
  have disjoint : Disjoint earlier later := by
    rw [Finset.disjoint_left]
    intro j left right
    exact Nat.lt_asymm (Finset.mem_filter.mp left).2 (Finset.mem_filter.mp right).2
  have partition : earlier ∪ later = Finset.univ.erase i := by
    ext j
    simp only [earlier, later, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true]
    omega
  rw [← partition, Finset.sum_union disjoint]

theorem sum_prefix_step {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n with j.val < i.val+1, x j) =
      (∑ j : Fin n with j.val < i.val, x j)+x i := by
  have partition : Finset.univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [partition, Finset.sum_insert (by simp)]
  exact add_comm _ _

theorem sum_suffix_step {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n with i.val ≤ j.val, x j) =
      (∑ j : Fin n with i.val < j.val, x j)+x i := by
  have partition : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin n => i.val < j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [partition, Finset.sum_insert (by simp)]
  exact add_comm _ _

end PEqualNP.ResolutionCover.BoundedComplement
