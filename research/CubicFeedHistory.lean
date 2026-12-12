import Mathlib

namespace PEqualNP.Research.CubicFeedHistory

theorem padding_two_consumes_carry (ready sample : Bool) :
    (2 + ready.toNat + (ready && sample).toNat) / 4 = (ready && sample).toNat := by
  cases ready <;> cases sample <;> decide

private theorem remove_tail (m word tail : ℕ) (mPos : 0 < m) (small : tail < m) :
    (m * word + tail) / m = word := by
  rw [show m * word + tail = tail + m * word by ring,
    Nat.add_mul_div_left _ _ mPos, Nat.div_eq_of_lt small, zero_add]

/-- Normalize after all ordinary right steps, once the established carry
potential has been divided by the full right address count. -/
theorem compact_weight (m w padding carry tail : ℕ)
    (mPos : 0 < m) (small : tail < m) :
    (m * (4*m + 4*w + padding + carry) + tail) / (4*m) =
      m + w + (padding + carry) / 4 := by
  rw [mul_comm 4 m, ← Nat.div_div_eq_div_mul, remove_tail _ _ _ mPos small,
    show m*4 + 4*w + padding + carry = (padding+carry) + 4*(m+w) by ring,
    Nat.add_mul_div_left _ _ (by decide), add_comm]

/-- At the preceding right step, the tail-parity delimiter is the
complement of the already consumed guard. -/
theorem preceding_weight (m w tail : ℕ) (ready sample : Bool)
    (mPos : 0 < m) (small : tail < m) :
    (m * (4*m + 4*w + 2 + ready.toNat + (ready && sample).toNat) + tail) / (2*m) =
      2*(m+w) + 1 + (ready && sample).toNat := by
  rw [mul_comm 2 m, ← Nat.div_div_eq_div_mul, remove_tail _ _ _ mPos small]
  cases ready <;> cases sample <;> simp <;> omega

theorem complement_delimiter (m w word tail : ℕ) (carry consumed : Bool)
    (mEven : m % 2 = 0)
    (weigh : m * (word + carry.toNat) + (if carry then 0 else tail) =
      2*(m+w) + 1 + consumed.toNat) :
    (if carry then 0 else tail % 2) = 1 - consumed.toNat := by
  have parity := congrArg (fun x : ℕ => x % 2) weigh
  rw [Nat.add_mod, Nat.mul_mod, mEven, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_mod] at parity
  cases carry <;> cases consumed <;> simp_all
  omega

/-- The last two write words, with their padding bits removed. -/
theorem final_word_views (quarter w padding : ℕ) (qPos : 0 < quarter)
    (pSmall : padding < 4) :
    (4 * (4*quarter + w) + padding) / (4*quarter) = 4 + w / quarter ∧
    (4 * (4*quarter + w) + padding) / (8*quarter) = 2 + w / (2*quarter) := by
  constructor
  · rw [← Nat.div_div_eq_div_mul, remove_tail 4 _ _ (by decide) pSmall,
      Nat.add_comm (4*quarter) w, Nat.add_mul_div_right _ _ qPos, add_comm]
  · rw [show 8*quarter = 4*(2*quarter) by ring, ← Nat.div_div_eq_div_mul,
      remove_tail 4 _ _ (by decide) pSmall]
    have twoPos : 0 < 2 * quarter := by omega
    rw [show 4*quarter + w = w + (2*quarter)*2 by ring,
      Nat.add_mul_div_left _ _ twoPos, add_comm]

theorem sample_and_padding_bits :
    (∀ n : Fin 4, (4 + n.val).testBit 2 = true ∧
      (4 + n.val).testBit 1 = decide (2 ≤ n.val)) ∧
    (∀ n : Fin 2, (2 + n.val).testBit 2 = false ∧
      (2 + n.val).testBit 1 = true) := by
  decide

/-- The positive shifts of a highest-pivot word exhaust all the
lower-coordinate tests. -/
theorem greatest_pivot_annihilation {F : Type*} [Field F]
    (read word : ℕ → F) (top : ℕ)
    (present : word top ≠ 0)
    (above : ∀ i > top, word i = 0)
    (vanish : ∀ s, 0 < s → s ≤ top →
      ∑ i ∈ Finset.range (top+1), read i * word (i+s) = 0) :
    ∀ i < top, read i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro iSmall
    let s := top - i
    have sum := vanish s (by dsimp [s]; omega) (by dsimp [s]; omega)
    have singled :
        (∑ j ∈ Finset.range (top+1), read j * word (j+s)) = read i * word (i+s) := by
      apply Finset.sum_eq_single i
      · intro j _ neq
        by_cases before : j < i
        · rw [ih j before (by omega), zero_mul]
        · rw [above (j+s) (by dsimp [s]; omega), mul_zero]
      · intro absent
        exact (absent (Finset.mem_range.mpr (by omega))).elim
    rw [singled, show i+s=top by dsimp [s]; omega] at sum
    exact (mul_eq_zero.mp sum).resolve_right present

/-- The sequence of shifted comparison taps has a unit diagonal.
Hence equal challenge outputs force all target bits to agree. -/
theorem triangular_target_identified {F : Type*} [Field F] (tap work target : ℕ → F)
    (width : ℕ) (unit : tap 0 = 1)
    (checks : ∀ i < width,
      ∑ j ∈ Finset.range (i+1), tap (i-j) * (work j - target j) = 0) :
    ∀ i < width, work i = target i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro iSmall
    have singled :
        (∑ j ∈ Finset.range (i+1), tap (i-j) * (work j - target j)) =
          tap (i-i) * (work i - target i) := by
      apply Finset.sum_eq_single i
      · intro j present neq
        have before : j < i := by
          have := Finset.mem_range.mp present
          omega
        rw [ih j before (by omega), sub_self, mul_zero]
      · intro absent
        exact (absent (Finset.mem_range.mpr (by omega))).elim
    have check := checks i iSmall
    rw [singled, Nat.sub_self, unit, one_mul] at check
    exact sub_eq_zero.mp check

end PEqualNP.Research.CubicFeedHistory

#print axioms PEqualNP.Research.CubicFeedHistory.padding_two_consumes_carry
#print axioms PEqualNP.Research.CubicFeedHistory.compact_weight
#print axioms PEqualNP.Research.CubicFeedHistory.preceding_weight
#print axioms PEqualNP.Research.CubicFeedHistory.complement_delimiter
#print axioms PEqualNP.Research.CubicFeedHistory.final_word_views
#print axioms PEqualNP.Research.CubicFeedHistory.sample_and_padding_bits
#print axioms PEqualNP.Research.CubicFeedHistory.greatest_pivot_annihilation
#print axioms PEqualNP.Research.CubicFeedHistory.triangular_target_identified
