import Mathlib

namespace PEqualNP.Research.CubicOrderRecognition

def bit {R : Type*} [Zero R] [One R] (value : Bool) : R :=
  if value then 1 else 0

def nae (left middle right : Bool) : Bool :=
  !(left == middle && middle == right)

theorem naeFailurePolynomial {R : Type*} [CommRing R] (left middle right : Bool) :
    (1 : R) - bit left - bit middle - bit right +
        bit left * bit middle + bit left * bit right + bit middle * bit right =
      bit (!(nae left middle right)) := by
  cases left <;> cases middle <;> cases right <;> simp [bit, nae]

theorem naeClauseSplit (left middle right : Bool) :
    (left || middle || right) = true ↔
      ∃ witness : Bool, nae left middle witness = true ∧ nae (!witness) right false = true := by
  cases left <;> cases middle <;> cases right <;> decide

theorem equalityFailurePolynomial {R : Type*} [CommRing R] (left right : Bool) :
    ((bit left : R) - bit right) ^ 2 = bit (!(left == right)) := by
  cases left <;> cases right <;> simp [bit]

theorem decreasingBitPolynomial {R : Type*} [CommRing R] (left right : Bool) :
    (bit left : R) * (bit left - bit right) = bit (left && !right) := by
  cases left <;> cases right <;> simp [bit]

theorem oddDecreasingBitPolynomial {K : Type*} [Field K] (two_ne_zero : (2 : K) ≠ 0)
    (left right : Bool) :
    ((((bit left : K) - bit right) ^ 2 + (bit left - bit right)) / 2) = bit (left && !right) := by
  cases left <;> cases right <;> simp [bit]
  field_simp [two_ne_zero]
  ring

theorem ternarySelector : ∀ left middle right : Bool,
    (bit left : ZMod 3) + bit middle + bit right = 1 ↔
      left.toNat + middle.toNat + right.toNat = 1 := by
  decide

theorem ternarySlack : ∀ selector literal : Bool,
    (∃ slack : Bool, (bit selector : ZMod 3) + bit slack = bit literal) ↔
      selector.toNat ≤ literal.toNat := by
  decide

theorem ternaryResidualSquare : ∀ value : ZMod 3,
    value ^ 2 = bit (decide (value ≠ 0)) := by
  decide

theorem ternaryBinaryDigitTest : ∀ value : ZMod 3,
    1 - (value - 2) ^ 2 = bit (decide (value = 2)) := by
  decide

def halfComparison (half code : ℕ) (input : Fin (2 * half)) : ℕ :=
  if input.val < half then 1 else 2 * code

theorem halfComparisonInside {half code : ℕ} (codeRange : code < half)
    (input : Fin (2 * half)) : halfComparison half code input < 2 * half := by
  unfold halfComparison
  split <;> omega

theorem twoImageSet {half code : ℕ} (halfPositive : 0 < half) :
    Set.range (halfComparison half code) = {1, 2 * code} := by
  ext output
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨input, rfl⟩
    by_cases lower : input.val < half <;> simp [halfComparison, lower]
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [halfComparison, halfPositive]
    · refine ⟨⟨half, by omega⟩, ?_⟩
      simp [halfComparison]

theorem decreasesAtBoundaryIff {half code : ℕ} (left right : Fin (2 * half))
    (adjacent : right.val = left.val + 1) :
    halfComparison half code right < halfComparison half code left ↔
      code = 0 ∧ left.val + 1 = half := by
  by_cases leftLower : left.val < half
  · by_cases rightLower : right.val < half
    · simp [halfComparison, leftLower, rightLower]
      omega
    · have boundary : left.val + 1 = half := by omega
      simp [halfComparison, leftLower, rightLower, boundary]
  · have rightUpper : ¬ right.val < half := by omega
    simp [halfComparison, leftLower, rightUpper]
    omega

theorem twoImageOrderIff {half code : ℕ} (halfPositive : 0 < half) :
    Monotone (halfComparison half code) ↔ code ≠ 0 := by
  constructor
  · intro ordered codeZero
    let low : Fin (2 * half) := ⟨half - 1, by omega⟩
    let high : Fin (2 * half) := ⟨half, by omega⟩
    have lowBeforeHigh : low ≤ high := by
      change half - 1 ≤ half
      omega
    have lowInLower : low.val < half := by
      change half - 1 < half
      omega
    have highInUpper : ¬ high.val < half := by
      change ¬ half < half
      simp
    have comparison := ordered lowBeforeHigh
    simp [halfComparison, lowInLower, highInUpper, codeZero] at comparison
  · intro codeNonzero left right ordered
    change left.val ≤ right.val at ordered
    by_cases leftLower : left.val < half
    · by_cases rightLower : right.val < half
      · simp [halfComparison, leftLower, rightLower]
      · simp only [halfComparison, leftLower, rightLower, ite_true, ite_false]
        omega
    · have rightUpper : ¬ right.val < half := by omega
      simp [halfComparison, leftLower, rightUpper]

end PEqualNP.Research.CubicOrderRecognition

#print axioms PEqualNP.Research.CubicOrderRecognition.naeFailurePolynomial
#print axioms PEqualNP.Research.CubicOrderRecognition.naeClauseSplit
#print axioms PEqualNP.Research.CubicOrderRecognition.equalityFailurePolynomial
#print axioms PEqualNP.Research.CubicOrderRecognition.decreasingBitPolynomial
#print axioms PEqualNP.Research.CubicOrderRecognition.oddDecreasingBitPolynomial
#print axioms PEqualNP.Research.CubicOrderRecognition.ternarySelector
#print axioms PEqualNP.Research.CubicOrderRecognition.ternarySlack
#print axioms PEqualNP.Research.CubicOrderRecognition.ternaryResidualSquare
#print axioms PEqualNP.Research.CubicOrderRecognition.ternaryBinaryDigitTest
#print axioms PEqualNP.Research.CubicOrderRecognition.halfComparisonInside
#print axioms PEqualNP.Research.CubicOrderRecognition.twoImageSet
#print axioms PEqualNP.Research.CubicOrderRecognition.decreasesAtBoundaryIff
#print axioms PEqualNP.Research.CubicOrderRecognition.twoImageOrderIff
