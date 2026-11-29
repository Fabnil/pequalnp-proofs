import QuantizedNegationMatchingLowerBound

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {r : ℕ}

/-- The copy at position `j` receives a scale that doubles with its position. -/
def positiveCopyScale (H : ℕ) (j : Fin r) : ℕ := H*2^j.val

theorem positiveCopyScale_pos (H : ℕ) (j : Fin r) (hPos : 0 < H) :
    0 < positiveCopyScale H j :=
  Nat.mul_pos hPos (Nat.two_pow_pos _)

theorem positiveCopyScale_le (H : ℕ) (j : Fin r) :
    positiveCopyScale H j ≤ H*2^r :=
  Nat.mul_le_mul_left H (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt.le)

theorem le_positiveCopyScale (H : ℕ) (j : Fin r) : H ≤ positiveCopyScale H j := by
  have unit : 1 ≤ (2 : ℕ)^j.val := Nat.succ_le_of_lt (Nat.two_pow_pos _)
  simpa only [positiveCopyScale, Nat.mul_one] using Nat.mul_le_mul_left H unit

@[simp] theorem positiveCopyScale_cast (H : ℕ) (j : Fin r) :
    (positiveCopyScale H j : ℝ) = (H : ℝ)*(2 : ℝ)^j.val := by
  simp [positiveCopyScale]

noncomputable def scaledPrefixMass (H I : ℕ) (j : Fin r) : ℝ :=
  (H : ℝ)+(I : ℝ)*∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0

private theorem sum_range_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℝ)^i) = (2 : ℝ)^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem prefix_scale_sum (H : ℕ) (j : Fin r) :
    (∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0) =
      (H : ℝ)*((2 : ℝ)^(j.val+1)-1) := by
  have range : (Finset.range r).filter (fun i => i ≤ j.val) = Finset.range (j.val+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun member => Nat.lt_succ_of_le member.2
    · exact fun member => ⟨member.trans_le (Nat.succ_le_of_lt j.isLt), Nat.le_of_lt_succ member⟩
  simp only [positiveCopyScale_cast]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ j.val then (H : ℝ)*(2 : ℝ)^i else 0)]
  rw [← Finset.sum_filter, range, ← Finset.mul_sum, sum_range_two]

theorem prefix_scale_sum_le (H : ℕ) (j : Fin r) :
    (∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0) ≤
      2*(positiveCopyScale H j : ℝ) := by
  rw [prefix_scale_sum, positiveCopyScale_cast, pow_succ]
  calc
    _ ≤ (H : ℝ)*((2 : ℝ)^j.val*2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem scaledPrefixMass_margin (H I c : ℕ) (j : Fin r) (hPos : 0 < H) (cPos : 0 < c)
    (small : I ≤ 28*c) :
    2*(1/200 : ℝ)*scaledPrefixMass H I j < (positiveCopyScale H j : ℝ)*(c : ℝ) := by
  let active : ℝ := (positiveCopyScale H j : ℝ)
  have activePos : 0 < active := by
    change 0 < (positiveCopyScale H j : ℝ)
    exact_mod_cast positiveCopyScale_pos H j hPos
  have initial : (H : ℝ) ≤ active := by
    change (H : ℝ) ≤ (positiveCopyScale H j : ℝ)
    exact_mod_cast le_positiveCopyScale H j
  have one : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c from cPos)
  have cap : (I : ℝ) ≤ 28*(c : ℝ) := by exact_mod_cast small
  have mass : scaledPrefixMass H I j ≤ (1+56*(c : ℝ))*active := by
    have penalty := mul_le_mul_of_nonneg_left (prefix_scale_sum_le H j)
      (Nat.cast_nonneg I : (0 : ℝ) ≤ (I : ℝ))
    have term := mul_le_mul_of_nonneg_right cap (mul_nonneg (by norm_num) activePos.le :
      0 ≤ 2*active)
    unfold scaledPrefixMass
    calc
      _ ≤ active + (28*(c : ℝ))*(2*active) := add_le_add initial (penalty.trans term)
      _ = _ := by ring
  calc
    _ ≤ 2*(1/200 : ℝ)*((1+56*(c : ℝ))*active) :=
      mul_le_mul_of_nonneg_left mass (by norm_num)
    _ = (2*(1/200 : ℝ)*(1+56*(c : ℝ)))*active := by ring
    _ < _ := by
      change (2*(1/200 : ℝ)*(1+56*(c : ℝ)))*active < active*(c : ℝ)
      rw [mul_comm active (c : ℝ)]
      exact mul_lt_mul_of_pos_right (by linarith only [one]) activePos

theorem positive_weight_bit_bound (T r : ℕ) :
    1+T*2^r < 2^(r+Nat.log2 (T+1)+1) := by
  have powerPos := Nat.two_pow_pos r
  have logBound : T+1 < 2^(Nat.log2 (T+1)+1) :=
    (Nat.log2_lt (by omega : T+1 ≠ 0)).mp (Nat.lt_succ_self _)
  calc
    _ ≤ (T+1)*2^r := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ < 2^(Nat.log2 (T+1)+1)*2^r := Nat.mul_lt_mul_of_pos_right logBound powerPos
    _ = _ := by rw [← pow_add]; congr 1; omega

end PEqualNP.SparsePartite.Collision
