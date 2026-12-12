import Mathlib

open scoped BigOperators

namespace ChartContrastTensor

/-- The difference basis preserves contrast units. The unit on a
monomial other than the anchor has coefficient zero on the anchor. -/
theorem contrast_unit {X F : Type*} [Fintype X] [DecidableEq F]
    (value : F → X → ℤ) (weight : X → ℤ) (anchor chosen : F)
    (hne : anchor ≠ chosen)
    (hunit : ∀ j, ∑ x, weight x * value j x = if j = chosen then 1 else 0) :
    (∑ x, weight x * value anchor x) = 0 ∧
      ∀ j, ∑ x, weight x * (value j x - value anchor x) =
        if j = chosen then 1 else 0 := by
  constructor
  · simpa [hne] using hunit anchor
  · intro j
    simp only [mul_sub, Finset.sum_sub_distrib, hunit, hne, ite_false, sub_zero]

/-- Integer certificates for local feature coordinates tensor to a
certificate for their product feature, with no cross-block terms. -/
theorem tensor_feature_sum {I : Type*} [Fintype I] [DecidableEq I]
    {Rows Features : I → Type*} [∀ i, Fintype (Rows i)]
    (value : ∀ i, Features i → Rows i → ℤ)
    (weight : ∀ i, Rows i → ℤ) (expected : ∀ i, Features i → ℤ)
    (hlocal : ∀ i j, ∑ x, weight i x * value i j x = expected i j)
    (feature : ∀ i, Features i) :
    (∑ x : ∀ i, Rows i,
      (∏ i, weight i (x i)) * (∏ i, value i (feature i) (x i))) =
        ∏ i, expected i (feature i) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Rows i) => weight i x * value i (feature i) x)]
  simp only [hlocal]

end ChartContrastTensor
