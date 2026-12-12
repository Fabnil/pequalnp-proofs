import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.AffineTradeTranslation

private theorem cost_sum_le {ι G : Type*} [AddCommGroup G]
    (terms : Finset ι) (value : ι → G) (cost : G → ℝ)
    (hzero : cost 0 = 0) (hadd : ∀ x y, cost (x + y) ≤ cost x + cost y) :
    cost (∑ i ∈ terms, value i) ≤ ∑ i ∈ terms, cost (value i) := by
  classical
  induction terms using Finset.induction_on with
  | empty => simp [hzero]
  | insert i terms hi hind =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add le_rfl hind)

/-- The cost of a signed affine translation is bounded by the summed costs
of translations from a common anchor. One application uses total variation
between an additive distribution and each of its shifts. -/
theorem affine_trade_cost {ι G : Type*} [AddCommGroup G]
    (terms : Finset ι) (sign : ι → ℤ) (value : ι → G) (target anchor : G)
    (cost : G → ℝ) (hzero : cost 0 = 0)
    (hadd : ∀ x y, cost (x + y) ≤ cost x + cost y)
    (hneg : ∀ x, cost (-x) = cost x)
    (hsign : ∀ i ∈ terms, sign i = 1 ∨ sign i = -1)
    (hone : (∑ i ∈ terms, sign i) = 1)
    (htrade : target = ∑ i ∈ terms, sign i • value i) :
    cost (target - anchor) ≤ ∑ i ∈ terms, cost (value i - anchor) := by
  have hdiff : (∑ i ∈ terms, sign i • (value i - anchor)) = target - anchor := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul,
      ← htrade]
  rw [← hdiff]
  apply (cost_sum_le terms _ cost hzero hadd).trans
  apply Finset.sum_le_sum
  intro i hi
  rcases hsign i hi with h | h
  · simp [h]
  · rw [h, neg_smul, one_zsmul, hneg]

/-- Two good pair profiles with the same first component can switch the
second component of a third profile while preserving its first component. -/
theorem pair_bridge {G α β : Type*} [AddCommGroup G]
    (first : α → G) (second : β → G) (x bridge : α) (witness reference : β) :
    (first x + second witness) - (first bridge + second witness) +
      (first bridge + second reference) = first x + second reference := by
  abel

/-- The pair bridge lifts a signed affine row trade without adding degree to
the row summaries. -/
theorem pair_affine_trade {ι G α β : Type*} [AddCommGroup G]
    (terms : Finset ι) (sign : ι → ℤ) (input bridge : ι → α) (witness : ι → β)
    (first : α → G) (second : β → G) (bad : α) (reference : β)
    (hone : (∑ i ∈ terms, sign i) = 1)
    (htrade : (∑ i ∈ terms, sign i • first (input i)) = first bad) :
    (∑ i ∈ terms, sign i •
       ((first (input i) + second (witness i)) -
        (first (bridge i) + second (witness i)) +
        (first (bridge i) + second reference))) = first bad + second reference := by
  simp only [pair_bridge, smul_add, Finset.sum_add_distrib, htrade,
    ← Finset.sum_smul, hone, one_smul]

end PEqualNP.Research.AffineTradeTranslation

#print axioms PEqualNP.Research.AffineTradeTranslation.affine_trade_cost
#print axioms PEqualNP.Research.AffineTradeTranslation.pair_affine_trade
