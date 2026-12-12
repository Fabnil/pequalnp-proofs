import Mathlib

open scoped BigOperators

namespace WalshSparsityCharacteristic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The local factor of a Walsh character. -/
def localSign (a b : Bool) : R := if a && b then -1 else 1

def walsh (x z : ι → Bool) : R := ∏ i, localSign (x i) (z i)

def diagonal (c s : R) (z : ι → Bool) : R := ∏ i, if z i then c - s else c + s

/-- Summing a pair of Walsh columns against factored weights leaves one
factor per agreeing coordinate and one per disagreeing coordinate. -/
theorem pair_kernel (c s : R) (x y : ι → Bool) :
    (∑ z : ι → Bool, diagonal c s z * walsh x z * walsh y z) =
      (2 * c) ^ (Fintype.card ι - hammingDist x y) * (2 * s) ^ hammingDist x y := by
  classical
  let w : ι → Bool → R := fun i b => (if b then c - s else c + s) *
    localSign (x i) b * localSign (y i) b
  have hsum (i : ι) : (∑ b : Bool, w i b) = if x i = y i then 2 * c else 2 * s := by
    rw [Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> simp [w, localSign, hx, hy] <;> ring
  have hcard : (Finset.univ.filter fun i => x i = y i).card =
      Fintype.card ι - hammingDist x y := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i => x i = y i)
    simp only [Finset.card_univ] at h
    change _ + hammingDist x y = _ at h
    omega
  calc
    _ = ∑ z : ι → Bool, ∏ i, w i (z i) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [w, diagonal, walsh, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, w i b := by
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset Bool)) w,
        Fintype.piFinset_univ]
    _ = _ := by
      simp only [hsum, Finset.prod_ite, Finset.prod_const, hcard, hammingDist]

def transform (D : Finset (ι → Bool)) (a : (ι → Bool) → R) (z : ι → Bool) : R :=
  ∑ x ∈ D, a x * walsh x z

theorem weighted_square (D : Finset (ι → Bool)) (a : (ι → Bool) → R) (c s : R) :
    (∑ z : ι → Bool, diagonal c s z * (transform D a z) ^ 2) =
      ∑ x ∈ D, ∑ y ∈ D,
        (a x * a y) * ((2 * c) ^ (Fintype.card ι - hammingDist x y) *
          (2 * s) ^ hammingDist x y) := by
  classical
  simp_rw [transform, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← pair_kernel]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

def coefficient (D : Finset (ι → Bool)) (a : (ι → Bool) → R) (k : ℕ) : R :=
  ∑ x ∈ D, ∑ y ∈ D, if hammingDist x y = k then a x * a y else 0

theorem weighted_square_by_distance (D : Finset (ι → Bool)) (a : (ι → Bool) → R)
    (c s : R) :
    (∑ z : ι → Bool, diagonal c s z * (transform D a z) ^ 2) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (coefficient D a k) * ((2 * c) ^ (Fintype.card ι - k) * (2 * s) ^ k) := by
  classical
  rw [weighted_square]
  simp_rw [coefficient, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [hammingDist_le_card_fintype]

omit [DecidableEq ι] in
theorem abs_coefficient_sum_le (D : Finset (ι → Bool)) (a : (ι → Bool) → ℝ)
    (s : Finset ℕ) :
    (∑ k ∈ s, |coefficient D a k|) ≤ (D.card : ℝ) * ∑ x ∈ D, (a x)^2 := by
  classical
  let term (k : ℕ) (x y : ι → Bool) := if hammingDist x y = k then a x * a y else 0
  have hle (k : ℕ) : |coefficient D a k| ≤ ∑ x ∈ D, ∑ y ∈ D, |term k x y| := by
    unfold coefficient
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ k ∈ s, ∑ x ∈ D, ∑ y ∈ D, |term k x y| :=
      Finset.sum_le_sum fun k _ => hle k
    _ ≤ (∑ x ∈ D, |a x|) ^ 2 := by
      rw [Finset.sum_comm, pow_two, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      simp only [term, apply_ite abs, abs_zero, abs_mul]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      by_cases h : hammingDist x y ∈ s
      · have he : s.filter (fun k => hammingDist x y = k) = {hammingDist x y} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun hk => hk.2.symm, fun hk => ⟨hk.symm ▸ h, hk.symm⟩⟩
        simp [he]
      · have he : s.filter (fun k => hammingDist x y = k) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro k hk hxy
          exact h (hxy ▸ hk)
        simpa [he] using (mul_nonneg (abs_nonneg (a x)) (abs_nonneg (a y)))
    _ ≤ _ := by
      simpa [mul_comm (D.card : ℝ)] using
        Finset.sum_mul_sq_le_sq_mul_sq D (fun x => |a x|) (fun _ => (1 : ℝ))

omit [DecidableEq ι] in
/-- The high-distance terms in the characteristic polynomial are small for
small |z|, regardless of the distance profile within the support. -/
theorem coefficient_tail (D : Finset (ι → Bool)) (a : (ι → Bool) → ℝ)
    (s : Finset ℕ) (K : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hK : ∀ k ∈ s, K ≤ k) :
    ‖∑ k ∈ s, (coefficient (R := ℝ) D a k : ℂ) * z ^ k‖ ≤
      ((D.card : ℝ) * ∑ x ∈ D, (a x)^2) * ‖z‖ ^ K := by
  calc
    _ ≤ ∑ k ∈ s, ‖(coefficient (R := ℝ) D a k : ℂ) * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, |coefficient D a k| * ‖z‖ ^ K := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg z) hz (hK k hk)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (abs_coefficient_sum_le D a s) (by positivity)

omit [DecidableEq ι] in
theorem exp_signedLevel_eq_diagonal (θ : ℝ) (z : ι → Bool) :
    Complex.exp (∑ i, (if z i then -(θ : ℂ) else θ) * Complex.I) =
      diagonal (Real.cos θ : ℂ) ((Real.sin θ : ℂ) * Complex.I) z := by
  rw [Complex.exp_sum]
  unfold diagonal
  apply Finset.prod_congr rfl
  intro i _
  cases z i
  · simp [Complex.exp_mul_I]
  · rw [Complex.exp_mul_I]
    simp [sub_eq_add_neg]

omit [DecidableEq ι] in
theorem ofReal_transform (D : Finset (ι → Bool)) (a : (ι → Bool) → ℝ) (z : ι → Bool) :
    (transform (R := ℝ) D a z : ℂ) = transform D (fun x => (a x : ℂ)) z := by
  simp [transform, walsh, localSign, apply_ite Complex.ofReal]

omit [DecidableEq ι] in
theorem ofReal_coefficient (D : Finset (ι → Bool)) (a : (ι → Bool) → ℝ) (k : ℕ) :
    (coefficient (R := ℝ) D a k : ℂ) = coefficient D (fun x => (a x : ℂ)) k := by
  simp [coefficient, apply_ite Complex.ofReal]

/-- The weighted spectral characteristic function is a degree-bounded distance
polynomial after removal of the common power of the cosine. -/
theorem characteristic_function (D : Finset (ι → Bool)) (a : (ι → Bool) → ℝ) (θ : ℝ) :
    (∑ z : ι → Bool, Complex.exp (∑ i, (if z i then -(θ : ℂ) else θ) * Complex.I) *
        ((transform (R := ℝ) D a z : ℂ) ^ 2)) / (2 : ℂ) ^ Fintype.card ι =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (coefficient (R := ℝ) D a k : ℂ) * ((Real.cos θ : ℂ) ^ (Fintype.card ι - k) *
          ((Real.sin θ : ℂ) * Complex.I) ^ k) := by
  classical
  simp_rw [exp_signedLevel_eq_diagonal, ofReal_transform, ofReal_coefficient]
  rw [weighted_square_by_distance, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ Fintype.card ι := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply (div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))).2
  simp only [mul_pow]
  rw [← pow_sub_mul_pow (2 : ℂ) hkn]
  ring

end WalshSparsityCharacteristic
