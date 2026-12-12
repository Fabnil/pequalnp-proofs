import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

namespace PEqualNP.Research.OddPowerMomentGuard

open scoped BigOperators

variable {K : Type*} [Field K]

private theorem weighted_moment_zero (points factors : Finset K)
    (vanishes : ∀ k : ℕ, 0 < k → k ≤ points.card → ∑ u ∈ points, u ^ k = 0) :
    ∀ k : ℕ, 0 < k → k + factors.card ≤ points.card →
      ∑ u ∈ points, u ^ k * ∏ v ∈ factors, (u - v) = 0 := by
  classical
  induction factors using Finset.induction_on with
  | empty =>
      intro k hk bound
      simpa using vanishes k hk (by simpa using bound)
  | @insert v factors absent ih =>
      intro k hk bound
      rw [Finset.card_insert_of_notMem absent] at bound
      calc
        _ = ∑ u ∈ points,
            (u ^ (k + 1) * (∏ w ∈ factors, (u - w)) -
              v * (u ^ k * ∏ w ∈ factors, (u - w))) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.prod_insert absent, pow_succ]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
            ih (k + 1) (by omega) (by omega), ih k hk (by omega)]
          simp

variable [CharP K 2]

/-- Positive even moments are Frobenius powers of smaller moments. -/
theorem positive_moment_zero_of_odd_moments_zero (a : ℕ) (points : Finset K)
    (size : points.card ≤ 2 * a)
    (oddVanishing : ∀ j : ℕ, j < a → ∑ u ∈ points, u ^ (2 * j + 1) = 0)
    (k : ℕ) (positive : 0 < k) (bound : k ≤ points.card) :
    ∑ u ∈ points, u ^ k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      by_cases hodd : k % 2 = 1
      · have exponent : k = 2 * (k / 2) + 1 := by omega
        rw [exponent]
        exact oddVanishing (k / 2) (by omega)
      · have exponent : k = k / 2 * 2 := by omega
        have smaller := ih (k / 2) (by omega) (by omega) (by omega)
        rw [exponent]
        simp_rw [pow_mul, ← frobenius_def]
        rw [← map_sum, smaller, map_zero]

/-- At most `2*a` distinct nonzero points cannot have all first `a` odd moments zero. -/
theorem nonempty_finset_has_nonzero_odd_moment (a : ℕ) (points : Finset K)
    (nonempty : points.Nonempty) (noZero : (0 : K) ∉ points)
    (size : points.card ≤ 2 * a) :
    ∃ j : ℕ, j < a ∧ ∑ u ∈ points, u ^ (2 * j + 1) ≠ 0 := by
  classical
  by_contra! oddVanishing
  obtain ⟨u, hu⟩ := nonempty
  have allVanishing := positive_moment_zero_of_odd_moments_zero a points size oddVanishing
  have isolating := weighted_moment_zero points (points.erase u) allVanishing 1 (by decide)
    (by have hp := Finset.card_pos.mpr ⟨u, hu⟩; rw [Finset.card_erase_of_mem hu]; omega)
  have sole : (∑ w ∈ points, w ^ (1 : ℕ) * ∏ v ∈ points.erase u, (w - v)) =
      u ^ (1 : ℕ) * ∏ v ∈ points.erase u, (u - v) := by
    apply Finset.sum_eq_single_of_mem u hu
    intro w hw hne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hw⟩) (sub_self w), mul_zero]
  have isolatedNonzero : u ^ (1 : ℕ) * (∏ v ∈ points.erase u, (u - v)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (fun he => noZero (he ▸ hu))) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hv).1.symm
  exact isolatedNonzero (sole ▸ isolating)

private def oddNonzeroSupport [DecidableEq K] (points : Multiset K) : Finset K :=
  points.toFinset.filter fun u => u ≠ 0 ∧ points.count u % 2 = 1

private theorem parity_nsmul {G : Type*} [AddCommMonoid G] (n : ℕ) (z : G)
    (cancels : z + z = 0) : n • z = if n % 2 = 1 then z else 0 := by
  calc
    _ = (n % 2 + 2 * (n / 2)) • z := by rw [Nat.mod_add_div]
    _ = (n % 2) • z := by rw [add_nsmul, mul_nsmul, two_nsmul, cancels, nsmul_zero, add_zero]
    _ = _ := by rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

omit [CharP K 2] in
private theorem sum_odd_nonzero_support {G : Type*} [AddCommMonoid G] [DecidableEq K]
    (points : Multiset K) (f : K → G) (atZero : f 0 = 0)
    (cancels : ∀ u, f u + f u = 0) :
    (points.map f).sum = ∑ u ∈ oddNonzeroSupport points, f u := by
  rw [Finset.sum_multiset_map_count, oddNonzeroSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [hu, atZero]
  · simp [parity_nsmul (points.count u) (f u) (cancels u), hu]

/-- Vanishing first moments of a short multiset of graph columns force its last sum to vanish.
The last coordinate can be any additive target whose indicated values cancel in pairs. -/
theorem multiset_graph_last_sum_zero {G : Type*} [AddCommMonoid G]
    (a : ℕ) (points : Multiset K) (psi : K → G) (atZero : psi 0 = 0)
    (cancels : ∀ u, psi u + psi u = 0) (size : points.card ≤ 2 * a)
    (oddVanishing : ∀ j : ℕ, j < a → (points.map fun u => u ^ (2 * j + 1)).sum = 0) :
    (points.map psi).sum = 0 := by
  classical
  let S := oddNonzeroSupport points
  have noZero : (0 : K) ∉ S := by simp [S, oddNonzeroSupport]
  have cardBound : S.card ≤ 2 * a :=
    (Finset.card_filter_le _ _).trans (points.toFinset_card_le.trans size)
  have setVanishing (j : ℕ) (hj : j < a) : ∑ u ∈ S, u ^ (2 * j + 1) = 0 := by
    have parity := sum_odd_nonzero_support points (fun u => u ^ (2 * j + 1))
      (zero_pow (by omega)) (fun _ => CharTwo.add_self_eq_zero _)
    exact parity.symm.trans (oddVanishing j hj)
  have empty : S = ∅ := by
    by_contra he
    obtain ⟨j, hj, hnz⟩ := nonempty_finset_has_nonzero_odd_moment a S
      (Finset.nonempty_iff_ne_empty.mpr he) noZero cardBound
    exact hnz (setVanishing j hj)
  simpa [S, empty] using sum_odd_nonzero_support points psi atZero cancels

end PEqualNP.Research.OddPowerMomentGuard

#print axioms PEqualNP.Research.OddPowerMomentGuard.nonempty_finset_has_nonzero_odd_moment
#print axioms PEqualNP.Research.OddPowerMomentGuard.multiset_graph_last_sum_zero
