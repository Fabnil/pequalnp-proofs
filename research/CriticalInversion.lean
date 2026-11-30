import FixedPivotSeparator
import InverseCircuitWiring
import CriticalPairOptimal

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b p r s : ℕ} {F : (Fin a → Bool) → Fin b → Bool}

def inverseParity (p : ℕ) (F : (Fin a → Bool) → Fin b → Bool) :
    (Fin (6*(b+a)+p) → Bool) → Bool :=
  pairParity p (inverseVerifier F true) (inverseVerifier F false)

theorem exists_inverseParity_negation_iff (positive : 0 < b+a)
    (shape : 6*(b+a)+p+1 = 2*2^r) :
    (∃ s, NegationComputes s r (inverseParity p F)) ↔ Function.Injective F :=
  (exists_pairParity_negation_iff positive shape).trans (inverseVerifier_disjoint_iff_injective F)

theorem inverseParity_negation_budget_ge (positive : 0 < a)
    (shape : 6*(b+a)+p+1 = 2*2^r) {t : ℕ} (source : NegationComputes s t (inverseParity p F)) :
    r ≤ t := by
  let i : Fin a := ⟨0,positive⟩
  let x : Fin a → Bool := fun _ => true
  have witness : inverseVerifier F true (queryWord (F x) i)
      (imageMaskWord (fun _ => false) x) = true :=
    (inverseVerifier_queryWord F true (F x) (fun _ => false) i x).mpr ⟨rfl,rfl⟩
  exact pairParity_negation_budget_ge (by omega) shape ⟨_,_,witness⟩ source

theorem inverseParity_negation_minimum (positive : 0 < a)
    (shape : 6*(b+a)+p+1 = 2*2^r) (injective : Function.Injective F) :
    IsLeast {t : ℕ | ∃ s, NegationComputes s t (inverseParity p F)} r := by
  refine ⟨(exists_inverseParity_negation_iff (by omega) shape).mpr injective,?_⟩
  rintro t ⟨_,source⟩
  exact inverseParity_negation_budget_ge positive shape source

def inverseFromCriticalBudget (a b r s : ℕ) : ℕ :=
  2+a*fixedPivotSeparatorBudget (b+a) r s

/-- One low-negation circuit for the indexed verifier pair yields every bit
of the preimage, with correctness on the full image of F. -/
theorem inverter_of_inverseParity_negationComputes (positive : 0 < b+a)
    (shape : 6*(b+a)+p+1 = 2*2^r) (compiled : NegationComputes s r (inverseParity p F)) :
    ∃ I : (Fin b → Bool) → Fin a → Bool,
      Cmp (Fin b) (Fin a) (inverseFromCriticalBudget a b r s) I ∧ Function.LeftInverse I F := by
  obtain ⟨d,separates,circuit⟩ := fixedPivotSeparator_of_pairParity_negationComputes positive shape compiled
  refine ⟨fun y i => d (queryWord y i),cmp_inverseBitsBySeparator circuit,?_⟩
  intro x
  funext i
  exact separator_reads_inverseBit F separates x i

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
