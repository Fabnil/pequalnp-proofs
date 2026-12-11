import Mathlib

namespace PEqualNP.Research.MatchingSquareProbes

open scoped BigOperators

/-- Every alternating-cycle flip preserves the product of the two permutation signs. -/
theorem sign_product_of_same_rows {V : Type*} [Fintype V] [DecidableEq V]
    (a b c d : Equiv.Perm V)
    (same : ∀ i, (c i = a i ∧ d i = b i) ∨ (c i = b i ∧ d i = a i)) :
    Equiv.Perm.sign a * Equiv.Perm.sign b = Equiv.Perm.sign c * Equiv.Perm.sign d := by
  have hperm : d * (a⁻¹ * c) = b := by
    ext i
    change d (a.symm (c i)) = b i
    by_cases hac : c i = a i
    · rw [hac, a.symm_apply_apply]
      rcases same i with h | h
      · exact h.2
      · exact h.2.trans (hac.symm.trans h.1)
    · have hcb : c i = b i := by
        rcases same i with h | h
        · exact (hac h.1).elim
        · exact h.1
      let j := a.symm (c i)
      have haj : a j = c i := a.apply_symm_apply (c i)
      have hji : j ≠ i := fun eq => hac (haj.symm.trans (congrArg a eq))
      rcases same j with h | h
      · exact (hji (c.injective (h.1.trans haj))).elim
      · exact h.2.trans (haj.trans hcb)
  have hsign := congrArg Equiv.Perm.sign hperm
  simp only [map_mul, map_inv] at hsign
  calc
    _ = Equiv.Perm.sign a * (Equiv.Perm.sign d *
        ((Equiv.Perm.sign a)⁻¹ * Equiv.Perm.sign c)) := by rw [hsign]
    _ = (Equiv.Perm.sign a * (Equiv.Perm.sign a)⁻¹) *
        (Equiv.Perm.sign c * Equiv.Perm.sign d) := by ac_rfl
    _ = _ := by simp

/-- The product of multiplicative weights also depends only on the two-row edge multisets. -/
theorem scaling_product_of_same_rows {V R : Type*} [Fintype V] [CommMonoid R]
    (weight : V → V → R) (a b c d : Equiv.Perm V)
    (same : ∀ i, (c i = a i ∧ d i = b i) ∨ (c i = b i ∧ d i = a i)) :
    (∏ i, weight i (a i)) * (∏ i, weight i (b i)) =
      (∏ i, weight i (c i)) * (∏ i, weight i (d i)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases same i with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [hc, hd]
  · rw [hc, hd, mul_comm]

/-- A weighted sum of one-dimensional forms cannot give an identity of larger dimension. -/
theorem card_le_of_weighted_rank_one_identity {V I F : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [Field F]
    (values : I → V → F) (weight : I → F)
    (identity : ∀ u v, (∑ k, weight k * values k u * values k v) =
      if u = v then 1 else 0) :
    Fintype.card V ≤ Fintype.card I := by
  let left : Matrix V I F := fun u k => weight k * values k u
  let right : Matrix I V F := values
  have hm : left * right = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact identity u v
  rw [← Matrix.rank_one (R := F), ← hm]
  exact (Matrix.rank_mul_le_left left right).trans (Matrix.rank_le_card_width left)

#print axioms sign_product_of_same_rows
#print axioms scaling_product_of_same_rows
#print axioms card_le_of_weighted_rank_one_identity

end PEqualNP.Research.MatchingSquareProbes
