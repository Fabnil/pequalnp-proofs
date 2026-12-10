import Std

namespace OrderedRectangularInfluence

theorem influenceBound {n m d i : Nat} (hd : d ≤ n)
    (cover : 2 ^ (n - d) ≤ (2 ^ m - 1) * 2 ^ i) :
    n + 1 ≤ m + d + i := by
  have posm : 0 < 2 ^ m := Nat.two_pow_pos m
  have posi : 0 < 2 ^ i := Nat.two_pow_pos i
  have less : 2 ^ m - 1 < 2 ^ m := by omega
  have hlt := Nat.lt_of_le_of_lt cover (Nat.mul_lt_mul_of_pos_right less posi)
  rw [← Nat.pow_add] at hlt
  have exponents : n - d < m + i := by
    by_cases lessExponents : n - d < m + i
    · exact lessExponents
    · have hl : m + i ≤ n - d := by omega
      have powers : 2 ^ (m + i) ≤ 2 ^ (n - d) := Nat.pow_le_pow_right (by decide) hl
      omega
  omega

theorem noReversalUp {upper : Nat → Nat → Nat}
    (ordered : ∀ y y' a b, y < y' → upper y a ≤ upper y' b)
    {y a : Nat} (strictStep : y < upper y a) :
    ∀ b, upper y a ≤ upper (upper y a) b :=
  fun b => ordered y (upper y a) a b strictStep

theorem noReversalDown {upper : Nat → Nat → Nat}
    (ordered : ∀ y y' a b, y < y' → upper y a ≤ upper y' b)
    {y a : Nat} (strictStep : upper y a < y) :
    ∀ b, upper (upper y a) b ≤ upper y a :=
  fun b => ordered (upper y a) y b a strictStep

end OrderedRectangularInfluence

#print axioms OrderedRectangularInfluence.influenceBound
#print axioms OrderedRectangularInfluence.noReversalUp
#print axioms OrderedRectangularInfluence.noReversalDown
