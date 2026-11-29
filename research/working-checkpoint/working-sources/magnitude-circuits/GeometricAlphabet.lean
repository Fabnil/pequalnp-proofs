import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

/-- The ordered grid consisting of zero and `τ * R^j` for `0 ≤ j ≤ m`. -/
noncomputable def geometricAlphabet (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    Alphabet (m + 1) where
  value := Fin.cases 0 (fun i => τ * R ^ i.val)
  strict := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j =>
            simpa only [Fin.cases_zero, Fin.cases_succ] using
              mul_pos hτ (pow_pos (lt_trans zero_lt_one hR) j.val)
    | succ i =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j =>
            have indexLt : i.val < j.val := Nat.lt_of_succ_lt_succ hij
            simpa only [Fin.cases_succ] using
              mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hR indexLt) hτ

@[simp] theorem geometricAlphabet_zero (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value 0 = 0 := rfl

@[simp] theorem geometricAlphabet_succ (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (i : Fin (m + 1)) : (geometricAlphabet m hτ hR).value i.succ = τ * R ^ i.val := rfl

theorem geometricAlphabet_firstPositive (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value (0 : Fin (m + 1)).succ = τ := by
  rw [geometricAlphabet_succ, Fin.val_zero, pow_zero, mul_one]

theorem geometricAlphabet_top (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value (Fin.last (m + 1)) = τ * R ^ m := by
  simpa only [Fin.succ_last, Fin.val_last] using
    geometricAlphabet_succ m hτ hR (Fin.last m)

theorem geometricAlphabet_spacing_eq (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (j : Fin (m + 1)) (hj : 0 < j.val) :
    (geometricAlphabet m hτ hR).value j.succ =
      R * (geometricAlphabet m hτ hR).value j.castSucc := by
  cases j using Fin.cases with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ i =>
      simp only [Fin.castSucc_succ, geometricAlphabet_succ, Fin.val_succ, Fin.val_castSucc,
        pow_succ]
      ring

theorem geometricAlphabet_spacing (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (j : Fin (m + 1)) (hj : 0 < j.val) :
    (geometricAlphabet m hτ hR).value j.succ ≤
      R * (geometricAlphabet m hτ hR).value j.castSucc :=
  (geometricAlphabet_spacing_eq m hτ hR j hj).le

/-- An exponent whose grid reaches `H`, with exponent zero when `H ≤ τ`. -/
noncomputable def geometricCeilingIndex (τ R H : ℝ) : ℕ :=
  ⌈Real.log (max 1 (H / τ)) / Real.log R⌉₊

theorem geometricAlphabet_ceil_top {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) (H : ℝ) :
    H ≤ (geometricAlphabet (geometricCeilingIndex τ R H) hτ hR).value
      (Fin.last (geometricCeilingIndex τ R H + 1)) := by
  rw [geometricAlphabet_top, mul_comm τ]
  have maxPos : 0 < max (1 : ℝ) (H / τ) := zero_lt_one.trans_le (le_max_left _ _)
  have logBound : Real.log (max 1 (H / τ)) ≤
      (geometricCeilingIndex τ R H : ℝ) * Real.log R :=
    (div_le_iff₀ (Real.log_pos hR)).mp (Nat.le_ceil _)
  have maxLe : max (1 : ℝ) (H / τ) ≤ R ^ geometricCeilingIndex τ R H :=
    (Real.log_le_log_iff maxPos (pow_pos (zero_lt_one.trans hR) _)).mp
      (by simpa only [Real.log_pow] using logBound)
  exact (div_le_iff₀ hτ).mp ((le_max_right _ _).trans maxLe)

end PEqualNP.ResolutionCover.LevelCircuits
