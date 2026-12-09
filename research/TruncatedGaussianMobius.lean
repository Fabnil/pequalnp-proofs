import Mathlib

namespace TruncatedGaussianMobius

open scoped BigOperators

/-- Gaussian binomial coefficients at base two, using the recurrence
that separates subspaces through a fixed line from those disjoint from it. -/
def gaussian : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian n k + (2 : ℤ) ^ (k + 1) * gaussian n (k + 1)

/-- Signed Möbius coefficients for the base-two subspace lattice. -/
def mobiusCoeff : ℕ → ℤ
  | 0 => 1
  | k + 1 => -((2 : ℤ) ^ k * mobiusCoeff k)

/-- The partial sum telescopes under the Gaussian Pascal recurrence. -/
theorem truncated (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), mobiusCoeff i * gaussian (n + 1) i) =
      -mobiusCoeff (k + 1) * gaussian n k := by
  induction k with
  | zero =>
      cases n <;> simp [gaussian, mobiusCoeff]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [gaussian, mobiusCoeff]
      ring

end TruncatedGaussianMobius

#print axioms TruncatedGaussianMobius.truncated
