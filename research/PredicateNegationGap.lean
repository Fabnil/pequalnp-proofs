import PredicateCollisionMap
import InverseParityCompiler

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private theorem critical_fischer_upper {n r g : ℕ} {f : (Fin n → Bool) → Bool}
    (shape : n+1 = 2*2^r) (source : Cb (Fin n) g f) :
    NegationComputes (nearFischerGateBudget n (2^(r+1)) g) (r+1) f := by
  apply negation_compiles_near_fischer_rank source (by positivity) le_rfl
  intro X
  have weight : hammingWeight X ≤ n := by
    unfold hammingWeight
    simpa only [Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter fun i => X i = true))
  have offset := nearFischerOffset_le f
  have atLeastOne : 0 < (2:ℕ)^r := by positivity
  rw [pow_succ]
  unfold nearFischerRank
  omega

variable {q p r g : ℕ} {φ : (Fin q → Bool) → Bool}

/-- Evaluation on an input whose last part witnesses a positive value
removes exactly the feasibility of Fischer's budget minus one. -/
theorem predicateCollisionParity_critical_iff
    (shape : 6*((q+1)+(q+1))+p+1 = 2*2^r) :
    (∃ s, NegationComputes s r (inverseParity p (predicateCollisionMap φ))) ↔ ∀ x, φ x = false :=
  (exists_inverseParity_negation_iff (by omega) shape).trans (predicateCollisionMap_injective_iff φ)

def predicateCollisionParityCriticalBound (q p g : ℕ) : ℕ :=
  let verifier := inverseVerifierGateBudget (q+1) (q+1) (g+2)
  pairParityPolynomialBound (6*((q+1)+(q+1))+p) verifier verifier (2*(q+1)+1)

/-- In this family the critical budget detects unsatisfiability even
when the total gate count is required to satisfy a polynomial bound. -/
theorem predicateCollisionParity_polynomial_critical_iff
    (shape : 6*((q+1)+(q+1))+p+1 = 2*2^r) (compiled : Cb (Fin q) g φ) :
    NegationComputes (predicateCollisionParityCriticalBound q p g) r
      (inverseParity p (predicateCollisionMap φ)) ↔ ∀ x, φ x = false := by
  constructor
  · intro possible
    exact (predicateCollisionParity_critical_iff shape).mp ⟨_,possible⟩
  · intro empty
    have backward : Cmp (Fin (q+1)) (Fin (q+1)) 0 id := Cmp.wire id
    have inverse : Function.LeftInverse id (predicateCollisionMap φ) := by
      intro x
      simp [predicateCollisionMap,empty,Fin.cons_self_tail]
    simpa only [predicateCollisionParityCriticalBound,Nat.zero_add] using
      inverseParity_negation_of_inverter (by omega) shape
        (cmp_predicateCollisionMap compiled) backward inverse

/-- For this succinct family, satisfiability changes the optimal number
of NOT gates by exactly one. -/
theorem predicateCollisionParity_negation_minimum (shape : 6*((q+1)+(q+1))+p+1 = 2*2^r)
    (compiled : Cb (Fin q) g φ) :
    IsLeast {t : ℕ | ∃ s, NegationComputes s t (inverseParity p (predicateCollisionMap φ))}
      (if ∀ x, φ x = false then r else r+1) := by
  by_cases empty : ∀ x, φ x = false
  · rw [ite_eq_left empty]
    exact inverseParity_negation_minimum (Nat.succ_pos _) shape
      ((predicateCollisionMap_injective_iff φ).mpr empty)
  · rw [ite_eq_right empty]
    have ordinary := cb_inverseParity p (cmp_predicateCollisionMap compiled)
    have upper := critical_fischer_upper shape ordinary
    refine ⟨⟨_,upper⟩,?_⟩
    rintro k ⟨s,possible⟩
    have low := inverseParity_negation_budget_ge (Nat.succ_pos _) shape possible
    by_contra! tooLow
    have equal : k = r := by omega
    subst k
    exact empty ((predicateCollisionParity_critical_iff shape).mp ⟨s,possible⟩)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
