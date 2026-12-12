import Mathlib

namespace PEqualNP.Research.AffineIntervalPrefix

def address (digits : Finset ℕ) : ℕ :=
  digits.sum (fun i => 2 ^ i)

/-- A binary prefix and the coordinate axes it contains have the same
linear tests for the zero value. -/
theorem prefix_linear_test {A : Type*} [AddCommMonoid A]
    (row : ℕ → A) (bound : ℕ) :
    (∀ digits : Finset ℕ, address digits ≤ bound → digits.sum row = 0) ↔
      ∀ i : ℕ, 2 ^ i ≤ bound → row i = 0 := by
  constructor
  · intro zeroOnPrefix i hi
    have h : address {i} ≤ bound := by simpa [address] using hi
    simpa using zeroOnPrefix {i} h
  · intro axes digits included
    apply Finset.sum_eq_zero
    intro i hi
    apply axes
    have bit_le : 2 ^ i ≤ address digits := by
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (2 ^ j)) hi
    exact bit_le.trans included

#print axioms prefix_linear_test

end PEqualNP.Research.AffineIntervalPrefix
