import CubicLiveTransport

namespace PEqualNP.Research.SaturatingCountPrefix

open PEqualNP.Research.CubicLiveTransport

theorem append_run_saturates {cap x : ℕ} (bits : List Bool) (hx : x ≤ cap)
    (h : cap ≤ 2 ^ bits.length * x) : appendRun cap bits x = cap := by
  induction bits generalizing x with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul] at h
    exact le_antisymm hx h
  | cons bit bits ih =>
    rw [appendRun]
    apply ih
    · exact min_le_right _ _
    · unfold appendLeft
      by_cases hclip : 2 * x + bit.toNat ≤ cap
      · rw [min_eq_left hclip]
        simp only [List.length_cons, pow_succ, mul_assoc] at h
        exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · rw [min_eq_right (Nat.le_of_not_ge hclip)]
        have hpos : (0 : ℕ) < 2 ^ bits.length := by positivity
        have hscale : 1 ≤ 2 ^ bits.length := by omega
        simpa using Nat.mul_le_mul_right cap hscale

/-- A carry traversing only ones survives and writes an all-zero emitted tail. -/
theorem sweep_ones {half : ℕ} (k : ℕ) {word finalWord tail : ℕ}
    (ones : word + 1 = (finalWord + 1) * 2 ^ (k + 1)) :
    sweep half (k + 1) ⟨word, 1, tail⟩ = ⟨finalWord, 1, 0⟩ := by
  induction k generalizing word tail with
  | zero =>
    simp only [zero_add, pow_one] at ones
    have hodd : word % 2 = 1 := by omega
    have hq : word / 2 = finalWord := by omega
    simp [sweep, next, hodd, hq]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at ones
    have hodd : word % 2 = 1 := by omega
    have hq : word / 2 + 1 = (finalWord + 1) * 2 ^ (k + 1) := by omega
    have hstep : next half ⟨word, 1, tail⟩ = ⟨word / 2, 1, 0⟩ := by simp [next, hodd]
    rw [sweep, hstep]
    exact ih hq

theorem short_edge_sweep {half k carry tail : ℕ} (scale : 2 ^ k = half)
    (hhalf : 2 ≤ half) (hc : carry ≤ 1) (ht : tail < half) :
    code (2 * half) (sweep half k ⟨2 * half, carry, tail⟩) = 8 * half + 2 * carry := by
  let init : Frame := ⟨2 * half, carry, tail⟩
  have hinit : valid (2 * half) init := ⟨hc, by change tail < 2 * half; omega⟩
  let result := sweep half k init
  have hword : result.word = 2 := by
    unfold result
    rw [sweep_word, scale]
    change 2 * half / half = 2
    exact Nat.mul_div_cancel _ (by omega)
  have hweight : weight (2 * half) result = 4 * half + 2 * carry := by
    unfold result
    rw [sweep_weight k hinit, scale]
    have htail : (if carry = 0 then tail else 0) < half := by split <;> omega
    change (2 * half * (2 * half + carry) + (if carry = 0 then tail else 0)) / half = _
    rw [show 2 * half * (2 * half + carry) + (if carry = 0 then tail else 0) =
        (if carry = 0 then tail else 0) + half * (4 * half + 2 * carry) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt htail, zero_add]
  have hcarry : result.carry = 0 := by
    have hvalid : result.carry ≤ 1 := (sweep_valid k hinit).1
    rcases (show result.carry = 0 ∨ result.carry = 1 by omega) with hz | ho
    · exact hz
    · simp [weight, hword, ho] at hweight
      omega
  have htail : result.tail = 2 * carry := by
    simp [weight, hword, hcarry] at hweight
    omega
  change CubicLiveTransport.code (2 * half) result = _
  simp only [CubicLiveTransport.code, hword, hcarry, htail]
  omega

end PEqualNP.Research.SaturatingCountPrefix

#print axioms PEqualNP.Research.SaturatingCountPrefix.append_run_saturates
#print axioms PEqualNP.Research.SaturatingCountPrefix.sweep_ones
#print axioms PEqualNP.Research.SaturatingCountPrefix.short_edge_sweep
