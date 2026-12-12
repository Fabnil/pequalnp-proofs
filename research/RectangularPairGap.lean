import Mathlib

namespace PEqualNP.Research.RectangularPairGap

theorem ordered_even_odd_pairs_exhaust (pairs : ℕ) (first : Fin pairs → Fin (2 * pairs))
    (evenFirst : ∀ i, (first i).val % 2 = 0)
    (apart : ∀ i j, i < j → (first i).val + 1 < (first j).val) :
    ∀ i, (first i).val = 2 * i.val := by
  let index (i : Fin pairs) : Fin pairs :=
    ⟨(first i).val / 2, by have hi := (first i).isLt; omega⟩
  have increasing : StrictMono index := by
    intro i j hij
    have separated := apart i j hij
    change (first i).val / 2 < (first j).val / 2
    omega
  intro i
  have correct : (first i).val / 2 = i.val :=
    congrArg Fin.val (congrFun increasing.eq_id i)
  have even := evenFirst i
  omega

theorem separated_pairs_bound_span (f : ℕ → ℕ) (ordered : Monotone f)
    (a b pairs : ℕ)
    (below : ∀ x, a ≤ x → x < b → f x < 2 * pairs)
    (cover : ∀ i < pairs, ∃ u, f u = 2 * i ∧ f (u + 1) = 2 * i + 1 ∧
      (u + 1 < a ∨ b ≤ u)) :
    ∀ x y, a ≤ x → x < b → a ≤ y → y < b → f y ≤ f x + 1 := by
  intro x y xa xb ya yb
  by_contra! wide
  let i := (f x + 1) / 2
  have iy : 2 * i < f y := by dsimp [i]; omega
  have ix : f x < 2 * i + 1 := by dsimp [i]; omega
  have small : i < pairs := by have upper := below y ya yb; omega
  obtain ⟨u, first, last, side⟩ := cover i small
  rcases side with left | right
  · have hx := ordered (show u + 1 ≤ x by omega)
    omega
  · have hy := ordered (show y ≤ u by omega)
    omega

#print axioms ordered_even_odd_pairs_exhaust
#print axioms separated_pairs_bound_span

end PEqualNP.Research.RectangularPairGap
