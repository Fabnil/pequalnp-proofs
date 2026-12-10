import Mathlib

namespace PEqualNP.Research.ClockExtremalSupport

open scoped BigOperators

variable {ι R : Type*} [AddCommMonoid R]

/-- Evaluation of a multilinear polynomial at a Boolean support. -/
def evaluate (coefficient : Finset ι → R) (support : Finset ι) : R :=
  ∑ monomial ∈ support.powerset, coefficient monomial

theorem evaluate_eq_top_coefficient (coefficient : Finset ι → R)
    (support : Finset ι) (zeroBelow : ∀ lower ⊂ support, coefficient lower = 0) :
    evaluate coefficient support = coefficient support := by
  unfold evaluate
  apply Finset.sum_eq_single_of_mem support (Finset.mem_powerset_self support)
  intro lower member unequal
  apply zeroBelow lower
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp member, unequal⟩

theorem minimal_nonzero_support_card (coefficient : Finset ι → R) (degree : ℕ)
    (bounded : ∀ monomial, degree < monomial.card → coefficient monomial = 0)
    (support : Finset ι) (nonzero : evaluate coefficient support ≠ 0)
    (earlier : ∀ lower ⊂ support, evaluate coefficient lower = 0) :
    support.card ≤ degree := by
  have lower_vanishes : ∀ lower ⊂ support, coefficient lower = 0 := by
    intro lower
    refine Finset.strongInductionOn lower ?_
    intro current hypothesis subset
    rw [← evaluate_eq_top_coefficient coefficient current]
    · exact earlier current subset
    · intro smaller proper
      exact hypothesis smaller proper (proper.trans subset)
  by_contra! too_many
  apply nonzero
  rw [evaluate_eq_top_coefficient coefficient support lower_vanishes]
  exact bounded support too_many

end PEqualNP.Research.ClockExtremalSupport

#print axioms PEqualNP.Research.ClockExtremalSupport.evaluate_eq_top_coefficient
#print axioms PEqualNP.Research.ClockExtremalSupport.minimal_nonzero_support_card
