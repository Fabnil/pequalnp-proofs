import Mathlib

open scoped BigOperators

namespace PrimePowerHammingSlice

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem choose_cast_at_power (r a k : ℕ) (hk : k ≤ p ^ r) :
    ((p ^ r + a).choose k : ZMod p) =
      (a.choose k : ZMod p) + if k = p ^ r then 1 else 0 := by
  let z : (ZMod p)[X] := X
  have split : (z + 1) ^ (p ^ r + a) = (z ^ (p ^ r) + 1) * (z + 1) ^ a := by
    rw [pow_add, add_pow_char_pow _ _ p r, one_pow]
  have coeff := congrArg (fun f : (ZMod p)[X] => f.coeff k) split
  have shift : (z ^ (p ^ r) * (z + 1) ^ a).coeff k = if k = p ^ r then 1 else 0 := by
    dsimp [z]
    rw [Polynomial.coeff_X_pow_mul']
    by_cases h : k = p ^ r
    · simp [h, Polynomial.coeff_X_add_one_pow]
    · simp [h, show ¬ p ^ r ≤ k by omega]
  simp only [add_mul, one_mul, coeff_add, shift] at coeff
  simpa only [z, coeff_X_add_one_pow] using coeff.trans (add_comm _ _)

theorem extension_count_cast (r i : ℕ) (hi : i < p ^ r) :
    ((2 * p ^ r - 1 - i).choose (p ^ r - i) : ZMod p) = if i = 0 then 1 else 0 := by
  have eq : 2 * p ^ r - 1 - i = p ^ r + (p ^ r - 1 - i) := by omega
  rw [eq, choose_cast_at_power r (p ^ r - 1 - i) (p ^ r - i) (by omega)]
  have hzero : (p ^ r - 1 - i).choose (p ^ r - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, Nat.cast_zero, zero_add]
  by_cases h : i = 0
  · subst i; simp
  · simp [h, show p ^ r - i ≠ p ^ r by omega]

theorem sum_slice_eq_empty_coefficient {α : Type*} [DecidableEq α]
    (ground : Finset α) (terms : Finset (Finset α)) (coeff : Finset α → ZMod p)
    (r : ℕ) (hground : ground.card = 2 * p ^ r - 1)
    (hterms : ∀ mon ∈ terms, mon ⊆ ground ∧ mon.card < p ^ r) :
    (∑ row ∈ ground.powersetCard (p ^ r),
      ∑ mon ∈ terms, if mon ⊆ row then coeff mon else 0) =
      if ∅ ∈ terms then coeff ∅ else 0 := by
  rw [Finset.sum_comm]
  have hterm (mon : Finset α) (hm : mon ∈ terms) :
      (∑ row ∈ ground.powersetCard (p ^ r), if mon ⊆ row then coeff mon else 0) =
        if mon = ∅ then coeff mon else 0 := by
    obtain ⟨hsub, hdeg⟩ := hterms mon hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter_powersetCard_subset _ _ _ hsub hdeg.le,
      hground, extension_count_cast r mon.card hdeg]
    simp [Finset.card_eq_zero]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_ite_eq' terms ∅ coeff

theorem exists_nonzero_on_prime_power_slice {α : Type*} [DecidableEq α]
    (ground : Finset α) (terms : Finset (Finset α)) (coeff : Finset α → ZMod p)
    (r : ℕ) (hground : ground.card = 2 * p ^ r - 1)
    (hterms : ∀ mon ∈ terms, mon ⊆ ground ∧ mon.card < p ^ r)
    (hmem : ∅ ∈ terms) (hnonzero : coeff ∅ ≠ 0) :
    ∃ row ⊆ ground, row.card = p ^ r ∧
      (∑ mon ∈ terms, if mon ⊆ row then coeff mon else 0) ≠ 0 := by
  by_contra! h
  have hzero : (∑ row ∈ ground.powersetCard (p ^ r),
      ∑ mon ∈ terms, if mon ⊆ row then coeff mon else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro row hr
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hr
    exact h row hsub hcard
  rw [sum_slice_eq_empty_coefficient ground terms coeff r hground hterms, ite_eq_left hmem] at hzero
  exact hnonzero hzero

end PrimePowerHammingSlice

#print axioms PrimePowerHammingSlice.choose_cast_at_power
#print axioms PrimePowerHammingSlice.extension_count_cast
#print axioms PrimePowerHammingSlice.sum_slice_eq_empty_coefficient
#print axioms PrimePowerHammingSlice.exists_nonzero_on_prime_power_slice
