import Std

namespace RectangularTwoChanges

theorem upwardPair {upper : Nat → Nat → Nat}
    (ordered : ∀ x y a b, x < y → upper x a ≤ upper y b)
    {x y z maxTap nextTap : Nat} (goesUp : x < y)
    (second : z = upper y nextTap) : upper x maxTap ≤ z := by
  rw [second]
  exact ordered x y maxTap nextTap goesUp

theorem downwardPair {upper : Nat → Nat → Nat}
    (ordered : ∀ x y a b, x < y → upper x a ≤ upper y b)
    {x y z minTap nextTap : Nat} (goesDown : y < x)
    (second : z = upper y nextTap) : z ≤ upper x minTap := by
  rw [second]
  exact ordered y x nextTap minTap goesDown

end RectangularTwoChanges

#print axioms RectangularTwoChanges.upwardPair
#print axioms RectangularTwoChanges.downwardPair
