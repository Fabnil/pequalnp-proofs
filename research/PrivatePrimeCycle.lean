import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order

open scoped BigOperators

namespace CauchyAgreement

private theorem prime_not_dvd_prod {α : Type} [DecidableEq α] {p : ℕ}
    (prime : p.Prime) (s : Finset α) (values : α → ℕ)
    (noDiv : ∀ i ∈ s, ¬ p ∣ values i) : ¬ p ∣ ∏ i ∈ s, values i := by
  induction s using Finset.induction_on with
  | empty => simpa using prime.not_dvd_one
  | insert i s hi step =>
    rw [Finset.prod_insert hi]
    exact prime.not_dvd_mul (noDiv i (Finset.mem_insert_self _ _))
      (step fun j hj => noDiv j (Finset.mem_insert_of_mem hj))

/-- If both alternating matchings agree with one rank-one matrix, neither denominator
product has a prime divisor private to its matching. The shift may be any permutation. -/
theorem alternating_matches_forbid_private_prime
    {k : ℕ} (shift : Equiv.Perm (Fin k)) (f g : Fin k → ℚ)
    (left right : Fin k → ℕ)
    (agreeLeft : ∀ i, f i * g i = (left i : ℚ)⁻¹)
    (agreeRight : ∀ i, f (shift i) * g i = (right i : ℚ)⁻¹)
    {p : ℕ} (prime : p.Prime) (i : Fin k) (divLeft : p ∣ left i) :
    ∃ j, p ∣ right j := by
  have inverses : (∏ i, (left i : ℚ)⁻¹) = ∏ i, (right i : ℚ)⁻¹ := by
    simp_rw [← agreeLeft, ← agreeRight, Finset.prod_mul_distrib, Equiv.prod_comp shift f]
  have prodEq : (∏ i, left i) = ∏ i, right i := by
    have invertProd (values : Fin k → ℕ) :
        (∏ i, (values i : ℚ)⁻¹) = (∏ i, (values i : ℚ))⁻¹ :=
      (map_prod (invMonoidHom : ℚ →* ℚ) (fun i => (values i : ℚ)) Finset.univ).symm
    rw [invertProd, invertProd] at inverses
    have rationalEq := inv_injective inverses
    exact_mod_cast rationalEq
  have divides : p ∣ ∏ j, right j := by
    rw [← prodEq]
    exact divLeft.trans (Finset.dvd_prod_of_mem left (Finset.mem_univ i))
  by_contra none
  exact prime_not_dvd_prod prime Finset.univ right (fun j _ h => none ⟨j,h⟩) divides

end CauchyAgreement
