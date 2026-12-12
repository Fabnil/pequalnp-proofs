import Mathlib

namespace UniformDepthThree

open Finset

theorem orthogonal_atom {α β : Type*} [DecidableEq β] (S E : Finset α)
    (P : Finset β) (f : β → α → ℤ) (sub : E ⊆ S)
    (atAtom : ∀ a ∈ P, ∀ x ∈ E, f a x = 1)
    (orth : ∀ a ∈ P, ∀ b ∈ P, (∑ x ∈ S, f a x * f b x) =
      if a = b then S.card else 0) :
    E.card * P.card ≤ S.card := by
  classical
  let K := fun x : α => ∑ a ∈ P, f a x
  have hev : ∀ x ∈ E, K x = P.card := by
    intro x hx
    calc
      K x = ∑ a ∈ P, (1 : ℤ) := sum_congr rfl (fun a ha => atAtom a ha x hx)
      _ = P.card := by simp
  have moment : (∑ x ∈ S, K x ^ 2) = (P.card : ℤ) * S.card := by
    calc
      (∑ x ∈ S, K x ^ 2) = ∑ x ∈ S, ∑ a ∈ P, ∑ b ∈ P, f a x * f b x := by
        simp only [K, pow_two, sum_mul, mul_sum]
        exact sum_congr rfl (fun x _ => sum_comm)
      _ = ∑ a ∈ P, ∑ b ∈ P, ∑ x ∈ S, f a x * f b x := by
        rw [sum_comm]
        exact sum_congr rfl (fun a _ => sum_comm)
      _ = (P.card : ℤ) * S.card := by
        have hsum : ∀ a ∈ P, (∑ b ∈ P, ∑ x ∈ S, f a x * f b x) = S.card := by
          intro a ha
          rw [sum_congr rfl (orth a ha)]
          simp [ha]
        rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul]
  have hmass : (E.card : ℤ) * (P.card : ℤ)^2 ≤ (P.card : ℤ) * S.card := calc
    _ = ∑ x ∈ E, K x ^ 2 := by
      rw [sum_congr rfl (fun x hx => congrArg (· ^ 2) (hev x hx)), sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, K x ^ 2 := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = _ := moment
  by_cases hp : P.card = 0
  · simp [hp]
  have hp' : 0 < (P.card : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hp)
  have h' : (E.card : ℤ)*P.card ≤ S.card := by
    apply Int.le_of_mul_le_mul_right _ hp'
    calc
      ((E.card : ℤ)*P.card)*P.card = (E.card : ℤ)*(P.card : ℤ)^2 := by ring
      _ ≤ (P.card : ℤ)*S.card := hmass
      _ = (S.card : ℤ)*P.card := by ring
  exact_mod_cast h'

/-- This is twice the coefficient from the low-degree basis count. -/
def twoBasisCoefficient (u : ℕ) : ℕ := 32+7*u+u*u

theorem four_margin_numerator (k u : ℕ) (hk : 4 ≤ k) :
    2*(k+4+u)*(u+6) ≤ k*twoBasisCoefficient u := by
  have h := Nat.mul_le_mul_left ((u+4)*(u+6)) hk
  unfold twoBasisCoefficient
  nlinarith only [h, Nat.zero_le (k*u*u), Nat.zero_le k]

theorem no_margin_numerator (k u : ℕ) (hk : 4 ≤ k) :
    4*(k+u)*(u+2) ≤ k*twoBasisCoefficient u := by
  have h := Nat.mul_le_mul_left (u*(u+2)) hk
  unfold twoBasisCoefficient
  nlinarith only [h, Nat.zero_le (k*u), Nat.zero_le k]

theorem four_margin_wide_charge (k u R : ℕ) (hk : 4 ≤ k)
    (basis : (2^k)*twoBasisCoefficient u ≤ 4*R) :
    (k+4+u)*((u+6)*2^k) ≤ 2*k*R := by
  have h := Nat.mul_le_mul_right (2^k) (four_margin_numerator k u hk)
  have hb := Nat.mul_le_mul_left k basis
  nlinarith only [h, hb]

theorem no_margin_wide_charge (k u R : ℕ) (hk : 4 ≤ k)
    (basis : (2^(k-4))*twoBasisCoefficient u ≤ 4*R) :
    (k+u)*((u+2)*2^k) ≤ 16*k*R := by
  have pow : 2^k = 16*2^(k-4) := by
    conv_lhs => rw [show k = 4+(k-4) by omega, pow_add]
    norm_num
  have h := Nat.mul_le_mul_right (2^k) (no_margin_numerator k u hk)
  have hb := Nat.mul_le_mul_left (16*k) basis
  rw [pow] at h ⊢
  nlinarith only [h, hb]

end UniformDepthThree
