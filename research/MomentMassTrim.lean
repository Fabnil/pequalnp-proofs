import Mathlib

namespace MomentMassTrim

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dictionary_mass (a : ι → ℝ) (sgn : ι → ℝ) (H : Finset ι) (δ : ℝ)
    (hsgn : ∀ i, (sgn i)^2 = 1)
    (hp : ∑ i, a i * sgn i * (if i ∈ H then sgn i else 1) ≤ δ)
    (hm : ∑ i, a i * sgn i * (if i ∈ H then sgn i else -1) ≤ δ) :
    ∑ i ∈ H, a i ≤ δ := by
  classical
  have hs :
      (∑ i, a i * sgn i * (if i ∈ H then sgn i else 1)) +
      (∑ i, a i * sgn i * (if i ∈ H then sgn i else -1)) =
      2 * (∑ i ∈ H, a i) := by
    rw [← sum_add_distrib, mul_sum]
    have hH : (univ : Finset ι).filter (fun i => i ∈ H) = H := by simp
    conv_rhs => rw [← hH, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ H
    · simp only [hi, ↓reduceIte]
      calc
        a i * sgn i * sgn i + a i * sgn i * sgn i = 2 * a i * (sgn i)^2 := by ring
        _ = 2 * a i := by rw [hsgn, mul_one]
    · simp [hi]
  linarith

theorem trim_weights (a : ι → ℝ) (K : ℕ) (δ T : ℝ)
    (hK : 0 < K) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (ha : ∀ i, 0 ≤ a i) (htotal : ∑ i, a i = 1)
    (hbudget : ∀ H : Finset ι, H.card ≤ K → ∑ i ∈ H, a i ≤ δ) :
    ∃ H : Finset ι,
      H.card < K ∧ ∑ i ∈ H, a i ≤ δ ∧
      let p : ι → ℝ := fun i => if i ∈ H then 0 else T * a i
      (∀ i, 0 ≤ p i ∧ p i ≤ T * (δ / K)) ∧
      (∑ i, (p i)^2) ≤ T^2 * (δ / K) ∧
      (∀ g : ι → ℝ, (∀ i, |g i| ≤ 1) →
        |(∑ i, p i * g i) - T * ∑ i, a i * g i| ≤ T * δ) := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let H := univ.filter (fun i => δ / K < a i)
  have hc : H.card < K := by
    by_contra! hlarge
    obtain ⟨C, hCH, hCK⟩ := exists_subset_card_eq hlarge
    have hCn : C.Nonempty := card_pos.mp (hCK.symm ▸ hK)
    have hstrict : ∑ _i ∈ C, δ / K < ∑ i ∈ C, a i := by
      exact sum_lt_sum_of_nonempty hCn (fun i hi => (mem_filter.mp (hCH hi)).2)
    have ht : ∑ _i ∈ C, δ / K = δ := by
      rw [sum_const, hCK, nsmul_eq_mul]
      field_simp
    exact (not_lt_of_ge (hbudget C hCK.le)) (ht ▸ hstrict)
  have hb := hbudget H hc.le
  refine ⟨H, hc, hb, ?_⟩
  let p : ι → ℝ := fun i => if i ∈ H then 0 else T * a i
  change (∀ i, 0 ≤ p i ∧ p i ≤ T * (δ / K)) ∧
    (∑ i, (p i)^2) ≤ T^2 * (δ / K) ∧ _
  have hp (i : ι) : 0 ≤ p i ∧ p i ≤ T * (δ / K) := by
    by_cases hi : i ∈ H
    · simp [p, hi, mul_nonneg hT (div_nonneg hδ hK'.le)]
    · have hlight : a i ≤ δ / K := le_of_not_gt fun hh => hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
      simp [p, hi, mul_nonneg hT (ha i), mul_le_mul_of_nonneg_left hlight hT]
  have hsum : (∑ i, p i) ≤ T := by
    calc
      _ ≤ ∑ i, T * a i := sum_le_sum (fun i _ => by
        by_cases hi : i ∈ H <;> simp [p, hi, mul_nonneg hT (ha i)])
      _ = T := by rw [← mul_sum, htotal, mul_one]
  refine ⟨hp, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (T * (δ / K)) * p i := sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hp i).2 (hp i).1
      _ ≤ T * (δ / K) * T := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hT (div_nonneg hδ hK'.le))
      _ = _ := by ring
  · intro g hg
    have he : (∑ i, p i * g i) - T * ∑ i, a i * g i =
        -(T * ∑ i ∈ H, a i * g i) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
      have hH : (univ : Finset ι).filter (fun i => i ∈ H) = H := by simp
      conv_rhs => rw [← hH, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ H <;> simp [p, hi, mul_assoc]
    rw [he, abs_neg, abs_mul, abs_of_nonneg hT]
    apply mul_le_mul_of_nonneg_left _ hT
    calc
      _ ≤ ∑ i ∈ H, |a i * g i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ H, a i := sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (ha i)]
        exact mul_le_of_le_one_right (ha i) (hg i)
      _ ≤ δ := hb

end MomentMassTrim
