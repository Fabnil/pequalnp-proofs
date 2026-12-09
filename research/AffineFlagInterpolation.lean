import Mathlib

open Polynomial
open scoped BigOperators

namespace PEqualNP.Research.AffineFlagInterpolation

/-- The leading coefficient forced by the affine cardinality spectrum. -/
theorem nonempty_coeff_on_geometric_grid (q : ℕ) (b : ℚ) (base : 1 < b)
    (p : Polynomial ℚ) (degree_bound : p.natDegree ≤ q + 1)
    (at_zero : p.eval 0 = 0) (at_powers : ∀ i ≤ q, p.eval (b ^ i) = 1) :
    p.coeff (q + 1) = -(∏ i ∈ Finset.range (q + 1), -(b ^ i))⁻¹ := by
  classical
  let indices := Finset.range (q + 1)
  let W : Polynomial ℚ := ∏ i ∈ indices, (X - C (b ^ i))
  let z : ℚ := ∏ i ∈ indices, -(b ^ i)
  let candidate : Polynomial ℚ := 1 - C z⁻¹ * W
  have positive : 0 < b := zero_lt_one.trans base
  have z_ne : z ≠ 0 := by
    dsimp [z]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (pow_ne_zero i positive.ne')
  have W_monic : W.Monic := monic_prod_X_sub_C (fun i => b ^ i) indices
  have W_degree : W.natDegree = q + 1 := by
    dsimp [W]
    rw [natDegree_prod_of_monic indices _ (fun i _ => monic_X_sub_C (b ^ i))]
    calc
      _ = ∑ _i ∈ indices, (1 : ℕ) := Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _
      _ = q + 1 := by simp [indices]
  have candidate_degree : candidate.natDegree ≤ q + 1 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one]
    exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans_eq W_degree)
  have candidate_zero : candidate.eval 0 = 0 := by
    have W_zero : W.eval 0 = z := by
      simp [W, z, eval_prod]
    simp [candidate, W_zero, z_ne]
  have candidate_power : ∀ i ≤ q, candidate.eval (b ^ i) = 1 := by
    intro i hi
    have W_root : W.eval (b ^ i) = 0 := by
      simp only [W, eval_prod]
      apply Finset.prod_eq_zero (i := i) (by simp [indices]; omega)
      simp
    simp [candidate, W_root]
  let points : Finset ℚ := insert 0 (indices.image (fun i => b ^ i))
  have power_injective : Function.Injective (fun i : ℕ => b ^ i) :=
    pow_right_injective₀ positive (ne_of_gt base)
  have points_card : points.card = q + 2 := by
    have nonzero_point : (0 : ℚ) ∉ indices.image (fun i => b ^ i) := by
      intro h
      obtain ⟨i, _, hzero⟩ := Finset.mem_image.mp h
      exact pow_ne_zero i positive.ne' hzero
    dsimp only [points]
    rw [Finset.card_insert_of_notMem nonzero_point,
      Finset.card_image_of_injective _ power_injective]
    simp [indices]
  have degree_lt (f : Polynomial ℚ) (h : f.natDegree ≤ q + 1) :
      f.degree < ↑points.card := by
    rw [points_card]
    exact f.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))
  have same : p = candidate := by
    apply eq_of_degrees_lt_of_eval_finset_eq points (degree_lt p degree_bound)
      (degree_lt candidate candidate_degree)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [at_zero, candidate_zero]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiq : i ≤ q := by simpa [indices, Nat.lt_succ_iff] using hi
      rw [at_powers i hiq, candidate_power i hiq]
  have W_coeff : W.coeff (q + 1) = 1 := by
    rw [← W_degree, coeff_natDegree, W_monic.leadingCoeff]
  rw [same]
  simp [candidate, coeff_one, coeff_C_mul, W_coeff, z, indices]

/-- Testing nonemptiness on every affine cardinality needs full interpolation
degree, irrespective of how the polynomial was obtained. -/
theorem nonempty_degree_on_geometric_grid (q : ℕ) (b : ℚ) (base : 1 < b)
    (p : Polynomial ℚ) (at_zero : p.eval 0 = 0)
    (at_powers : ∀ i ≤ q, p.eval (b ^ i) = 1) : q + 1 ≤ p.natDegree := by
  by_contra! too_small
  have nonzero_coeff : p.coeff (q + 1) ≠ 0 := by
    rw [nonempty_coeff_on_geometric_grid q b base p too_small.le at_zero at_powers]
    apply neg_ne_zero.mpr
    apply inv_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact neg_ne_zero.mpr (pow_ne_zero i (zero_lt_one.trans base).ne')
  exact nonzero_coeff (coeff_eq_zero_of_natDegree_lt too_small)

end PEqualNP.Research.AffineFlagInterpolation

#print axioms PEqualNP.Research.AffineFlagInterpolation.nonempty_coeff_on_geometric_grid
#print axioms PEqualNP.Research.AffineFlagInterpolation.nonempty_degree_on_geometric_grid
