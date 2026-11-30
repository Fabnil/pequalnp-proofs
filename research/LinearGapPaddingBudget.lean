import QuadraticPaddingRadius

namespace PEqualNP.ResolutionCover.ConnectedGap

/-- Five further radius steps absorb the additional augmentation term while
preserving the quadratic row budget. -/
theorem exists_linear_gap_padding_radius (U : ℕ) : ∃ r : ℕ, 0 < r ∧
    (42*U+88)*4^r+126*12^r ≤ 16^r ∧ 16^r ≤ 2^120*(U+1)^2 := by
  obtain ⟨r₀, _, fit, cap⟩ := exists_quadratic_padding_radius U
  refine ⟨r₀+5, by omega, ?_, ?_⟩
  · calc
      _ = ((42*U+88)*4^r₀)*4^5 + (126*12^5)*12^r₀ := by
        simp only [pow_add]
        ring
      _ ≤ ((42*U+88)*4^r₀)*16^5 + (36*16^5)*12^r₀ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by decide)) (Nat.mul_le_mul_right _ (by decide))
      _ = ((42*U+88)*4^r₀+36*12^r₀)*16^5 := by ring
      _ ≤ 16^r₀*16^5 := Nat.mul_le_mul_right _ fit
      _ = _ := by rw [pow_add]
  · calc
      _ = 16^r₀*16^5 := by rw [pow_add]
      _ ≤ (2^100*(U+1)^2)*16^5 := Nat.mul_le_mul_right _ cap
      _ = _ := by ring

/-- The smallest multiple of `b` strictly above `L` is at most one step away. -/
theorem exists_next_multiple (L b : ℕ) (bPos : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ L < m*b ∧ m*b ≤ L+b := by
  refine ⟨L/b+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ L bPos
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self L b) b

/-- Rounding the lower gap scale up to an integer gives a legal circuit
threshold, still below the upper edge of the rounding interval. -/
theorem exists_linear_gap_threshold (N T : ℕ) (big : 2 ≤ N) (upper : T ≤ 168*N)
    (le : N ≤ T) : ∃ k : ℕ, k ≤ T ∧ max (1 : ℝ) ((T : ℝ)/32768) ≤ (k : ℝ) ∧
      (k : ℝ) < (N : ℝ)/168+1 := by
  let x : ℝ := (N : ℝ)/168
  have nPos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have xPos : 0 < x := div_pos nPos (by norm_num)
  have nBound : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast le
  have tBound : (T : ℝ) ≤ 168*(N : ℝ) := by exact_mod_cast upper
  refine ⟨⌈x⌉₊, Nat.ceil_le.mpr ?_, max_le ?_ ?_, Nat.ceil_lt_add_one xPos.le⟩
  · dsimp [x]
    linarith only [nBound, nPos]
  · exact_mod_cast (Nat.one_le_ceil_iff.mpr xPos)
  · have across : (T : ℝ)/32768 ≤ x := by
      dsimp [x]
      linarith only [tBound, nPos]
    exact across.trans (Nat.le_ceil x)

end PEqualNP.ResolutionCover.ConnectedGap
