import Mathlib

namespace PEqualNP.Research.ThreeAffineDetectorDegree

theorem disjointSixNumerator {R : Type*} [CommRing R] (x y z : R) :
    (z - 1) * ((x - z) * x * y + (y - z) * y * x) =
      (1 - z) * (x * y * (2 * z - (x + y))) := by
  ring

theorem intersectingSixNumerator {R : Type*} [CommRing R] (x y z : R) :
    (z - 1) * (2 * z * (x - z) * (y - z) +
      (x - z) * (x - 2 * z) * (y - z) + (y - z) * (y - 2 * z) * (x - z)) =
      (1 - z) * ((x + y - z - z) * ((x + y - z) * z - x * y)) := by
  ring

def nonzeroBit (x : ZMod 3) : ZMod 3 := if x = 0 then 0 else 1

theorem disjointResidue : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    nonzeroBit (x + y) + (z - (x + y)) * (x * y * (2 * z - (x + y))) = 1 := by
  decide

theorem intersectingResidue : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    nonzeroBit (x + y - z) +
      (z - (x + y - z)) * ((x + y - z - z) * ((x + y - z) * z - x * y)) = 1 := by
  decide

theorem scoreSubstitution : ∀ m triples planes z : ZMod 3,
    let score := 8 * planes - 2 * triples
    nonzeroBit m + (1 - m) * triples + (m - 4) * planes - (1 - z) * score =
      nonzeroBit m + (z - m) * score := by
  decide

end PEqualNP.Research.ThreeAffineDetectorDegree

#print axioms PEqualNP.Research.ThreeAffineDetectorDegree.disjointSixNumerator
#print axioms PEqualNP.Research.ThreeAffineDetectorDegree.intersectingSixNumerator
#print axioms PEqualNP.Research.ThreeAffineDetectorDegree.disjointResidue
#print axioms PEqualNP.Research.ThreeAffineDetectorDegree.intersectingResidue
#print axioms PEqualNP.Research.ThreeAffineDetectorDegree.scoreSubstitution
