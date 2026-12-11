import Mathlib

namespace OddExtremalLookahead

/-- The coefficient omitting a single Boolean pin determines its value
once the sign of the coefficient using all pins is fixed. -/
theorem omitted_pin_coefficient {R : Type*} [Ring R] (target : Bool) (other full : R)
    (h : (if target then 1 else -1) * other = full) :
    (if target then 0 else 1) * other = -full * (if target then 0 else 1) := by
  cases target
  · simp at h
    simp [← h]
  · simp

/-- Each non-distinguished preimage has an equal-weight partner. After
clearing the common denominator, only the distinguished preimage can
contribute an odd amount. -/
theorem distinguished_fibre_weight {n h active : ℕ} (pair : Fin n → ℕ) (binary : active ≤ 1)
    (balance : active + 2 * ∑ i, pair i = 2 ^ h) :
    active = if h = 0 then 1 else 0 := by
  cases h with
  | zero =>
    simp at balance ⊢
    omega
  | succ h =>
    simp [pow_succ] at balance ⊢
    omega

theorem unit_distinguisher_excludes_other_weight {n active : ℕ} (pair : Fin n → ℕ)
    (binary : active ≤ 1) (balance : active + 2 * ∑ i, pair i = 1) :
    active = 1 ∧ ∀ i, pair i = 0 := by
  have act := distinguished_fibre_weight pair binary (h := 0) (by simpa using balance)
  simp at act
  refine ⟨act, ?_⟩
  have zero : ∑ i, pair i = 0 := by omega
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (pair j))).mp zero
    i (Finset.mem_univ i)

/-- A rectangular fibre with one distinguished point and only pairs of
other points cannot carry unit mass at weight one quarter per point. -/
theorem no_constant_quarter_weights (pairs : ℕ) : 1 + 2 * pairs ≠ 4 := by omega

#print axioms omitted_pin_coefficient
#print axioms distinguished_fibre_weight
#print axioms unit_distinguisher_excludes_other_weight
#print axioms no_constant_quarter_weights

end OddExtremalLookahead
