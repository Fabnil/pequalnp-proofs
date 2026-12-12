import Mathlib

namespace PEqualNP.Research.OrderedThresholdComparison

/-- A comparison matrix has nested rows and cannot contain the exact
    parity pattern on two parity-mixed classes. -/
theorem no_comparison_checkerboard {α : Type*} [LinearOrder α]
    (x₀ x₁ y₀ y₁ : α) (even₀ : y₀ ≤ x₀) (even₁ : y₁ ≤ x₁)
    (odd₀ : x₀ < y₁) (odd₁ : x₁ < y₀) : False :=
  (not_lt_of_ge even₀) (odd₀.trans_le (even₁.trans odd₁.le))

/-- Opposite prefix parities with a remaining free bit cannot share either
    coordinate of the two-stream comparison state. -/
theorem opposite_future_labels_have_distinct_coordinates
    {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (f₀ f₁ : α → γ) (g₀ g₁ : β → γ)
    (f₀o : Monotone f₀) (f₁o : Monotone f₁)
    (g₀o : Monotone g₀) (g₁o : Monotone g₁)
    (u u' : α) (v v' : β)
    (yes₀ : g₀ v ≤ f₀ u) (no₀ : f₀ u' < g₀ v')
    (yes₁ : g₁ v' ≤ f₁ u') (no₁ : f₁ u < g₁ v) :
    u ≠ u' ∧ v ≠ v' := by
  constructor
  · intro eq
    subst u'
    rcases le_total v v' with ordered | ordered
    · exact (not_lt_of_ge ((g₁o ordered).trans yes₁)) no₁
    · exact (not_lt_of_ge ((g₀o ordered).trans yes₀)) no₀
  · intro eq
    subst v'
    rcases le_total u u' with ordered | ordered
    · exact (not_lt_of_ge (yes₀.trans (f₀o ordered))) no₀
    · exact (not_lt_of_ge (yes₁.trans (f₁o ordered))) no₁

end PEqualNP.Research.OrderedThresholdComparison

#print axioms PEqualNP.Research.OrderedThresholdComparison.no_comparison_checkerboard
#print axioms PEqualNP.Research.OrderedThresholdComparison.opposite_future_labels_have_distinct_coordinates
