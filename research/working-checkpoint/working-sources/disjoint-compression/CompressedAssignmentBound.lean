import CompressDisjointMax

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- The assignment lower bound after compressing all affine regions. -/
theorem compressed_disjoint_assignment_gate_bound (t r : ℕ) (positive : 0 < t)
    (sparse : r ≤ 4 * t) (C : Circuit (Input (512 * t) 1) s)
    (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * 2 * (C.nonlinearGates.card + 1) *
      ((512 * t) ^ 2 + C.nonlinearGates.card + 1) := by
  obtain ⟨s', D, size_bound, shape, semantics⟩ := compress_disjoint_max C maxOnly disjoint
  have approxD : Approximates (512 * t) 1 (fun w => eval D w D.output) ε := by
    rw [show (fun w => eval D w D.output) = (fun w => eval C w C.output) from funext semantics]
    exact approx
  have lower := disjoint_binary_assignment_gate_bound t r positive sparse D shape.maxOnly ε
    error_nonneg radius approxD (BinaryDisjointMax.policy D shape)
  have upper : s' ≤ 2 * (C.nonlinearGates.card + 1) *
      ((512 * t) ^ 2 + C.nonlinearGates.card + 1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Input, Fintype.card_prod, Fintype.card_fin,
      one_mul, pow_two] using size_bound
  calc
    _ ≤ (512 * t + 1) * s' := lower
    _ ≤ (512 * t + 1) * (2 * (C.nonlinearGates.card + 1) *
        ((512 * t) ^ 2 + C.nonlinearGates.card + 1)) := Nat.mul_le_mul_left _ upper
    _ = _ := by simp only [mul_assoc]

private theorem assignment_maxima_of_square (n a k : ℕ)
    (bound : 2 ^ (2 * k) ≤ (n + 1) * 2 * (a + 1) * (n ^ 2 + a + 1)) :
    2 ^ k ≤ 2 * (n + 1) * (n ^ 2 + 1) * (a + 1) := by
  let factor := 2 * (n + 1) * (n ^ 2 + 1)
  have product : n ^ 2 + a + 1 ≤ (n ^ 2 + 1) * (a + 1) := by
    calc
      _ ≤ n ^ 2 + a + 1 + n ^ 2 * a := Nat.le_add_right _ _
      _ = _ := by ring
  have factor_pos : 0 < factor := by dsimp [factor]; positivity
  have factor_bound : factor ≤ factor * factor := by
    calc
      factor = factor * 1 := (mul_one _).symm
      _ ≤ factor * factor := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt factor_pos)
  have squared : (2 ^ k) ^ 2 ≤ (factor * (a + 1)) ^ 2 := by
    calc
      _ = 2 ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm k 2]
      _ ≤ (n + 1) * 2 * (a + 1) * (n ^ 2 + a + 1) := bound
      _ ≤ (n + 1) * 2 * (a + 1) * ((n ^ 2 + 1) * (a + 1)) :=
        Nat.mul_le_mul_left _ product
      _ = factor * (a + 1) ^ 2 := by dsimp [factor]; ring
      _ ≤ (factor * factor) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ factor_bound
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp squared

/-- At error at most `15n/8192`, the number of maxima has an explicit exponential lower bound. -/
theorem disjoint_assignment_maxima_large_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε) (error : ε ≤ 15 * ((512 * t : ℕ) : ℝ) / 8192)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (8 * t) ≤ 2 * (512 * t + 1) * ((512 * t) ^ 2 + 1) * (C.nonlinearGates.card + 1) := by
  have radius : 4 * ε + (t : ℝ) / 4 < ((4 * t : ℕ) : ℝ) + 1 := by
    push_cast at error ⊢
    linarith only [error]
  have bound := compressed_disjoint_assignment_gate_bound t (4 * t) positive le_rfl
    C maxOnly disjoint ε error_nonneg radius approx
  rw [show 104 * t - 22 * (4 * t) = 2 * (8 * t) by omega] at bound
  exact assignment_maxima_of_square _ _ _ bound

/-- At error at most `n/4096`, the exponential term for the number of maxima is `2^(41t)`. -/
theorem disjoint_assignment_maxima_small_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε) (error : ε ≤ ((512 * t : ℕ) : ℝ) / 4096)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (41 * t) ≤ 2 * (512 * t + 1) * ((512 * t) ^ 2 + 1) * (C.nonlinearGates.card + 1) := by
  have radius : 4 * ε + (t : ℝ) / 4 < (t : ℝ) + 1 := by
    push_cast at error
    linarith only [error, Nat.cast_nonneg (α := ℝ) t]
  have bound := compressed_disjoint_assignment_gate_bound t t positive (by omega)
    C maxOnly disjoint ε error_nonneg radius approx
  rw [show 104 * t - 22 * t = 2 * (41 * t) by omega] at bound
  exact assignment_maxima_of_square _ _ _ bound

end PEqualNP.ResolutionCover.Assignment
