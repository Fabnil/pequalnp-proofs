import Mathlib

namespace KT17RationalWeights

theorem exp_center_between {s : ℝ} {m : ℕ} (hm : 0 < m)
    (hlinear : 2 * s ≤ (m : ℝ)) (hsquare : 2 * s ^ 2 ≤ (m : ℝ)) :
    Real.exp (-s - 1) ≤ (1 - s / (m : ℝ)) ^ m ∧
      (1 - s / (m : ℝ)) ^ m ≤ Real.exp (-s) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let x : ℝ := 1 - s / (m : ℝ)
  have hx : 0 < x := by
    dsimp [x]
    have hs' : s / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hmR).mpr (by linarith)
    linarith
  have hlogUpper : (m : ℝ) * Real.log x ≤ -s := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hmR.le
    have hcancel : (m : ℝ) * (x - 1) = -s := by
      dsimp [x]
      field_simp; ring
    simpa only [hcancel] using h
  have hsx : s ≤ (s + 1) * x := by
    have hprod : s * (s + 1) ≤ (m : ℝ) := by nlinarith only [hlinear, hsquare]
    have hquot : s * (s + 1) / (m : ℝ) ≤ 1 := (div_le_iff₀ hmR).mpr (by simpa using hprod)
    dsimp [x]
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (s + 1) s]
    linarith
  have hlogLower : -s - 1 ≤ (m : ℝ) * Real.log x := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have hmLog := mul_le_mul_of_nonneg_left (show 1 - x⁻¹ ≤ Real.log x by linarith) hmR.le
    have hcancel : (m : ℝ) * (1 - x⁻¹) = -(s / x) := by
      field_simp
      have hxid : (m : ℝ) * x = (m : ℝ) - s := by
        dsimp [x]
        field_simp
      linarith
    rw [hcancel] at hmLog
    have hquot : s / x ≤ s + 1 := (div_le_iff₀ hx).mpr hsx
    linarith
  change Real.exp (-s - 1) ≤ x ^ m ∧ x ^ m ≤ Real.exp (-s)
  have fold : Real.exp ((m : ℝ) * Real.log x) = x ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [← fold]
  exact ⟨Real.exp_le_exp.mpr hlogLower, Real.exp_le_exp.mpr hlogUpper⟩

theorem kt17_parameters :
    let β : ℚ := 31 / 50
    let k : ℚ := 301 / 100
    let α : ℚ := 19 / 100
    let a := (k - 2) * β / (2 + k * β)
    (k - 2) / k < β ∧ β = 1 - 2 * α ∧ a = 3131 / 19331 ∧
      a + 1 / 200 < 9 / 50 ∧ 9 / 50 < α ∧ α < 198 / 1000 := by
  norm_num

end KT17RationalWeights
