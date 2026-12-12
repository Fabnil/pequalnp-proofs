import Mathlib

/-! Algebraic identities used to compare the clause and parity encodings. -/

namespace LocalParityProofIdentities

variable {R : Type*} [CommRing R]

/-- The indicators of the four odd assignments in 0/1 coordinates. -/
def oddIndicators (x y z : R) : R :=
  x * (1 - y) * (1 - z) + (1 - x) * y * (1 - z) +
  (1 - x) * (1 - y) * z + x * y * z

/-- The indicators of the four even assignments in 0/1 coordinates. -/
def evenIndicators (x y z : R) : R :=
  (1 - x) * (1 - y) * (1 - z) + x * y * (1 - z) +
  x * (1 - y) * z + (1 - x) * y * z

theorem odd_indicators_char_two [CharP R 2] (x y z : R) :
    oddIndicators x y z = x + y + z := by
  calc
    _ = x + y + z - 2 * (x * y + x * z + y * z) + (2 * 2) * x * y * z := by
      unfold oddIndicators
      ring
    _ = _ := by simp [show (2 : R) = 0 from CharP.cast_eq_zero R 2]

theorem even_indicators_char_two [CharP R 2] (x y z : R) :
    evenIndicators x y z = 1 + x + y + z := by
  calc
    _ = 1 - oddIndicators x y z := by
      unfold evenIndicators oddIndicators
      ring
    _ = 1 - (x + y + z) := by rw [odd_indicators_char_two]
    _ = _ := by
      have h (u : R) : -u = u := by
        have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
        apply neg_eq_iff_add_eq_zero.mpr
        rw [← two_mul, h2, zero_mul]
      rw [sub_eq_add_neg, h]
      ring

private theorem sign_factor (x a : R) (h : a * a = 1) :
    (1 + a * x) * (x - a) = a * (x ^ 2 - 1) := by
  calc
    _ = a * (x ^ 2 - 1) + (1 - a * a) * x := by ring
    _ = _ := by rw [h]; ring

/-- The unnormalized sign indicator of a bad pattern is in the ideal of its
parity equation and the three sign axioms. All displayed terms have variable
degree at most six in x, y, z. -/
theorem wrong_sign_pattern (x y z a b c charge : R)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (bad : a * b * c = -charge) :
    (1 + a * x) * (1 + b * y) * (1 + c * z) * (x * y * z - charge) =
      (-2 * charge) * ((1 + a * x) * (1 + b * y) * (1 + c * z)) +
      a * (x ^ 2 - 1) * y * z * (1 + b * y) * (1 + c * z) +
      a * b * (y ^ 2 - 1) * z * (1 + a * x) * (1 + c * z) +
      a * b * c * (z ^ 2 - 1) * (1 + a * x) * (1 + b * y) := by
  have hbad : a * b * c - charge = -2 * charge := by rw [bad]; ring
  calc
    _ = ((1 + a * x) * (x - a)) * y * z * (1 + b * y) * (1 + c * z) +
        a * ((1 + b * y) * (y - b)) * z * (1 + a * x) * (1 + c * z) +
        a * b * ((1 + c * z) * (z - c)) * (1 + a * x) * (1 + b * y) +
        (a * b * c - charge) * ((1 + a * x) * (1 + b * y) * (1 + c * z)) := by ring
    _ = _ := by rw [sign_factor x a ha, sign_factor y b hb, sign_factor z c hc, hbad]; ring

/-- The linear inequality of a three-literal clause differs from the weighted
indicators of satisfying assignments by its single bad indicator. -/
theorem linear_clause_identity (x y z : R) :
    x + y + z - 1 + (1 - x) * (1 - y) * (1 - z) =
      x * y * (1 - z) + x * (1 - y) * z + (1 - x) * y * z + 2 * (x * y * z) := by
  ring

end LocalParityProofIdentities

#print axioms LocalParityProofIdentities.odd_indicators_char_two
#print axioms LocalParityProofIdentities.even_indicators_char_two
#print axioms LocalParityProofIdentities.wrong_sign_pattern
#print axioms LocalParityProofIdentities.linear_clause_identity
