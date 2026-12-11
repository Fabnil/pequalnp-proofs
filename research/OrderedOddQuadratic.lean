import Mathlib

namespace PEqualNP.Research.OrderedOddQuadratic

def IsBinary {K : Type*} [Zero K] [One K] (value : K) : Prop :=
  value = 0 ∨ value = 1

theorem booleanAffinePair {K : Type*} [Field K] (two_ne_zero : (2 : K) ≠ 0)
    {base left right : K}
    (atNone : IsBinary base) (atLeft : IsBinary (base + left))
    (atRight : IsBinary (base + right)) (atBoth : IsBinary (base + left + right)) :
    left = 0 ∨ right = 0 := by
  by_contra! nonzero
  rcases atNone with baseZero | baseOne
  · subst base
    simp only [zero_add] at atLeft atRight atBoth
    have leftOne := atLeft.resolve_left nonzero.1
    have rightOne := atRight.resolve_left nonzero.2
    rcases atBoth with sumZero | sumOne
    · apply two_ne_zero
      linear_combination sumZero - leftOne - rightOne
    · apply one_ne_zero (α := K)
      linear_combination sumOne - leftOne - rightOne
  · subst base
    have leftZero : (1 : K) + left = 0 := by
      apply atLeft.resolve_right
      intro one
      apply nonzero.1
      linear_combination one
    have rightZero : (1 : K) + right = 0 := by
      apply atRight.resolve_right
      intro one
      apply nonzero.2
      linear_combination one
    rcases atBoth with sumZero | sumOne
    · apply one_ne_zero (α := K)
      linear_combination leftZero + rightZero - sumZero
    · apply two_ne_zero
      linear_combination leftZero + rightZero - sumOne

def affineEval {K ι : Type*} [Field K] [Fintype ι]
    (constant : K) (coefficient : ι → K) (input : ι → Bool) : K :=
  constant + ∑ i, if input i then coefficient i else 0

theorem booleanAffineAtMostOne {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (two_ne_zero : (2 : K) ≠ 0) (constant : K) (coefficient : ι → K)
    (binary : ∀ input, IsBinary (affineEval constant coefficient input))
    {i j : ι} (distinct : i ≠ j) : coefficient i = 0 ∨ coefficient j = 0 := by
  have sample (support : Finset ι) : IsBinary (constant + ∑ k ∈ support, coefficient k) := by
    have value := binary (fun k => decide (k ∈ support))
    simpa only [affineEval, decide_eq_true_eq, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter] using value
  have atNone := sample ∅
  have atLeft := sample {i}
  have atRight := sample {j}
  have atBoth := sample {i, j}
  simp only [Finset.sum_empty, add_zero, Finset.sum_singleton] at atNone atLeft atRight
  have pairSum : ∑ k ∈ ({i, j} : Finset ι), coefficient k = coefficient i + coefficient j := by
    simp [Finset.sum_insert, distinct]
  rw [pairSum, ← add_assoc] at atBoth
  exact booleanAffinePair two_ne_zero atNone atLeft atRight atBoth

theorem decreasingDifferenceTest {K : Type*} [Field K] (two_ne_zero : (2 : K) ≠ 0)
    {difference : K} (possible : difference = -1 ∨ IsBinary difference) :
    difference * (difference - 1) ≠ 0 ↔ difference = -1 := by
  rcases possible with neg | binary
  · subst difference
    have product : (-1 : K) * (-1 - 1) = 2 := by ring
    rw [product]
    exact ⟨fun _ => rfl, fun _ => two_ne_zero⟩
  · rcases binary with zero | one
    · subst difference
      simp
    · subst difference
      have impossible : (1 : K) ≠ -1 := by
        intro eq
        apply two_ne_zero
        linear_combination eq
      simp [impossible]

theorem orderedBooleanTriple (first middle last : Bool)
    (leftOrdered : first.toNat ≤ middle.toNat) (rightOrdered : middle.toNat ≤ last.toNat)
    (noTripleFibre : ¬ (first = middle ∧ middle = last)) : first = false ∧ last = true := by
  cases first <;> cases middle <;> cases last <;> simp_all

theorem fixedUpperForcesFeedback {Time : Type*} (feedback : Time → Fin 3 → Bool)
    (leftOrdered : ∀ t, (feedback t 0).toNat ≤ (feedback t 1).toNat)
    (rightOrdered : ∀ t, (feedback t 1).toNat ≤ (feedback t 2).toNat)
    (noTripleFibre : ∀ t, ¬ (feedback t 0 = feedback t 1 ∧ feedback t 1 = feedback t 2)) :
    (feedback · 0) = (fun _ => false) ∧ (feedback · 2) = (fun _ => true) := by
  constructor <;> funext t
  · exact (orderedBooleanTriple _ _ _ (leftOrdered t) (rightOrdered t) (noTripleFibre t)).1
  · exact (orderedBooleanTriple _ _ _ (leftOrdered t) (rightOrdered t) (noTripleFibre t)).2

theorem fixedFeedbackKillsMixedClockTerm {K : Type*} [CommRing K]
    {constant left right mixed : K}
    (atLeft : constant + left = constant) (atRight : constant + right = constant)
    (atBoth : constant + left + right + mixed = constant) : mixed = 0 := by
  linear_combination atBoth - atLeft - atRight

end PEqualNP.Research.OrderedOddQuadratic

#print axioms PEqualNP.Research.OrderedOddQuadratic.booleanAffinePair
#print axioms PEqualNP.Research.OrderedOddQuadratic.booleanAffineAtMostOne
#print axioms PEqualNP.Research.OrderedOddQuadratic.decreasingDifferenceTest
#print axioms PEqualNP.Research.OrderedOddQuadratic.orderedBooleanTriple
#print axioms PEqualNP.Research.OrderedOddQuadratic.fixedUpperForcesFeedback
#print axioms PEqualNP.Research.OrderedOddQuadratic.fixedFeedbackKillsMixedClockTerm
