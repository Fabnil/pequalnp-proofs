import Mathlib.Data.Nat.Choose.Basic

namespace PEqualNP.ResolutionCover.RationalSimulation

private theorem pow_choose_comparison {u e : ℕ} (eu : e ≤ u) (q : ℕ) :
    u ^ q * e.choose q ≤ e ^ q * u.choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have step : u * (e - q) ≤ e * (u - q) := calc
      _ = e * u - u * q := by rw [Nat.mul_sub_left_distrib, Nat.mul_comm u e]
      _ ≤ e * u - e * q := Nat.sub_le_sub_left (Nat.mul_le_mul_right q eu) _
      _ = _ := (Nat.mul_sub_left_distrib e u q).symm
    have factor (x n : ℕ) : x ^ (q + 1) * n.choose (q + 1) * (q + 1) =
        (x ^ q * n.choose q) * (x * (n - q)) := by
      rw [Nat.pow_succ, Nat.mul_assoc (x ^ q * x), Nat.choose_succ_right_eq]
      ac_rfl
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
    rw [factor u e, factor e u]
    exact Nat.mul_le_mul ih step

/-- A prescribed `q`-set occupies at most the `(e/u)^q` fraction of all
`e`-subsets, expressed without divisions. -/
theorem choose_repair_ratio_pow_bound {u e q : ℕ} (qe : q ≤ e) (eu : e ≤ u) :
    u ^ q * (u - q).choose (e - q) ≤ e ^ q * u.choose e := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos qe)
  calc
    _ = (u ^ q * e.choose q) * (u - q).choose (e - q) := by ac_rfl
    _ ≤ (e ^ q * u.choose q) * (u - q).choose (e - q) :=
      Nat.mul_le_mul_right _ (pow_choose_comparison eu q)
    _ = e ^ q * (u.choose q * (u - q).choose (e - q)) := Nat.mul_assoc _ _ _
    _ = e ^ q * (u.choose e * e.choose q) :=
      congrArg (e ^ q * ·) (Nat.choose_mul (n := u) qe).symm
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem repair_choose_le_of_choose_bound {u e q M : ℕ} (qe : q ≤ e) (eu : e ≤ u)
    (bound : u.choose e ≤ M * (u - q).choose (e - q)) : u.choose q ≤ M * e.choose q := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right eu q))
  calc
    _ = u.choose e * e.choose q := (Nat.choose_mul qe).symm
    _ ≤ (M * (u - q).choose (e - q)) * e.choose q := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

/-- If each of `M` terms covers at most as many repairs as a prescribed
`q`-set, their count is at least `(u/e)^q`, expressed without divisions. -/
theorem repair_pow_le_of_choose_bound {u e q M : ℕ} (qe : q ≤ e) (eu : e ≤ u)
    (bound : u.choose e ≤ M * (u - q).choose (e - q)) : u ^ q ≤ M * e ^ q := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right eu q))
  calc
    _ ≤ e ^ q * u.choose e := choose_repair_ratio_pow_bound qe eu
    _ ≤ e ^ q * (M * (u - q).choose (e - q)) := Nat.mul_le_mul_left _ bound
    _ = _ := by ac_rfl

theorem repair_linear_le_of_choose_bound {u e M : ℕ} (one : 1 ≤ e) (eu : e ≤ u)
    (bound : u.choose e ≤ M * (u - 1).choose (e - 1)) : u ≤ M * e := by
  simpa only [Nat.pow_one] using repair_pow_le_of_choose_bound one eu bound

end PEqualNP.ResolutionCover.RationalSimulation
