import Mathlib

namespace PEqualNP.Research.OddAffinePlaneScore

def tripleNumerator {R : Type*} [CommRing R] (m : R) : R := m * (m - 1) * (m - 2)

theorem disjointNumerator {R : Type*} [CommRing R] (x y z : R) :
    tripleNumerator x + tripleNumerator y + 6 * (z - 1) * x * y =
      tripleNumerator (x + y) + 3 * (x * y * (2 * z - (x + y))) := by
  unfold tripleNumerator
  ring

theorem intersectingNumerator {R : Type*} [CommRing R] (x y z : R) :
    tripleNumerator x + tripleNumerator y - tripleNumerator z +
        6 * (z - 1) * (x - z) * (y - z) =
      tripleNumerator (x + y - z) +
        3 * ((x + y - z - z) * ((x + y - z) * z - x * y)) := by
  unfold tripleNumerator
  ring

/-- Divide the plane identity over the integers before reducing modulo a prime. -/
theorem disjointScore (x y z planes triples : ℤ)
    (hp : 24 * planes = tripleNumerator x + tripleNumerator y + 6 * (z - 1) * x * y)
    (ht : 6 * triples = tripleNumerator (x + y)) :
    8 * planes - 2 * triples = x * y * (2 * z - (x + y)) := by
  have h : 24 * planes = 6 * triples + 3 * (x * y * (2 * z - (x + y))) := by
    rw [hp, disjointNumerator, ht]
  omega

/-- The integer cancellation is valid also for intersecting arms. -/
theorem intersectingScore (x y z planes triples : ℤ)
    (hp : 24 * planes = tripleNumerator x + tripleNumerator y - tripleNumerator z +
      6 * (z - 1) * (x - z) * (y - z))
    (ht : 6 * triples = tripleNumerator (x + y - z)) :
    8 * planes - 2 * triples = (x + y - z - z) * ((x + y - z) * z - x * y) := by
  have h : 24 * planes = 6 * triples +
      3 * ((x + y - z - z) * ((x + y - z) * z - x * y)) := by
    rw [hp, intersectingNumerator, ht]
  omega

theorem disjointScore_ne_zero {R : Type*} [Field R] (x y z : R)
    (h2 : (2 : R) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y = 0) :
    x * y * (2 * z - (x + y)) ≠ 0 := by
  rw [h, sub_zero]
  exact mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero h2 hz)

theorem intersectingScore_ne_zero {R : Type*} [Field R] (x y z : R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y - z = 0) :
    (x + y - z - z) * ((x + y - z) * z - x * y) ≠ 0 := by
  rw [h, zero_sub, zero_mul, zero_sub]
  exact mul_ne_zero (neg_ne_zero.mpr hz) (neg_ne_zero.mpr (mul_ne_zero hx hy))

def detector {p : ℕ} (count score : ZMod p) : ZMod p :=
  1 - (1 - count ^ (p - 1)) * (1 - score ^ (p - 1))

theorem detector_one {p : ℕ} [Fact p.Prime] (count score : ZMod p)
    (h : count ≠ 0 ∨ score ≠ 0) : detector count score = 1 := by
  rcases h with countNe | scoreNe
  · simp [detector, ZMod.pow_card_sub_one_eq_one countNe]
  · simp [detector, ZMod.pow_card_sub_one_eq_one scoreNe]

theorem detector_zero {p : ℕ} [hp : Fact p.Prime] : detector (0 : ZMod p) 0 = 0 := by
  have h : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  simp [detector, h]

end PEqualNP.Research.OddAffinePlaneScore

#print axioms PEqualNP.Research.OddAffinePlaneScore.disjointScore
#print axioms PEqualNP.Research.OddAffinePlaneScore.intersectingScore
#print axioms PEqualNP.Research.OddAffinePlaneScore.disjointScore_ne_zero
#print axioms PEqualNP.Research.OddAffinePlaneScore.intersectingScore_ne_zero
#print axioms PEqualNP.Research.OddAffinePlaneScore.detector_one
#print axioms PEqualNP.Research.OddAffinePlaneScore.detector_zero
