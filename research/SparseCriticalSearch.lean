import UnambiguousSparseSearch
import SparseCoverCheck
import SparseAssignmentCheck

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.SparseTriples (Formula Board Satisfies occurrences)

variable {v m p r s : ℕ} {len : Fin m → ℕ}

def sparseAssignmentParity (p : ℕ) (U : Finset (Fin v)) (F : Formula v m len) :
    (Fin (6*(v+v)+p) → Bool) → Bool :=
  witnessParity p (sparseAssignmentVerifier U F)

theorem cb_sparseCoverParity (p : ℕ) (U : Finset (Fin v)) (F : Formula v m len) :
    Cb (Fin (6*(v+(Board U F).card)+p))
      (witnessParityOrdinaryBudget v (Board U F).card p (sparseCoverVerifierBudget (Board U F)))
      (sparseCoverParity p U F) :=
  cb_witnessParity p (cb_sparseCoverVerifier U F)

theorem sparseCoverParity_negation_minimum (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v+(Board U F).card) (shape : 6*(v+(Board U F).card)+p+1 = 2*2^r)
    (unique : HasAtMostOneExtension U F) :
    IsLeast {t : ℕ | ∃ s, NegationComputes s t (sparseCoverParity p U F)} r :=
  witnessParity_negation_minimum positive shape ((sparseCoverVerifier_unambiguous_iff U F).mpr unique)

/-- A small critical implementation of the covering problem decides each
pinned CNF input by checking the extracted cover word. -/
theorem cb_hasSparseExtension_of_coverParity (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v+(Board U F).card) (shape : 6*(v+(Board U F).card)+p+1 = 2*2^r)
    (compiled : NegationComputes s r (sparseCoverParity p U F)) :
    Cb (Fin v) (extractedWitnessBudget v (Board U F).card r s +
      sparseCoverVerifierBudget (Board U F))
      (fun X => decide (∃ Y, sparseAssignmentVerifier U F X Y = true)) := by
  apply Cb.congr (cb_hasWitness_of_witnessParity_negationComputes positive shape
    (cb_sparseCoverVerifier U F) compiled)
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,sparseAssignmentVerifier_iff]
  exact sparseCoverVerifier_exists_iff U F X

/-- Decode the covering selector and recompile the direct assignment
version at its own critical arity. -/
theorem sparseAssignmentParity_negation_of_coverParity (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v) (coverShape : 6*(v+(Board U F).card)+p+1 = 2*2^r)
    {q t : ℕ} (assignmentShape : 12*v+q+1 = 2*2^t)
    (compiled : NegationComputes s r (sparseCoverParity p U F)) :
    NegationComputes (witnessParityPolynomialBound v v q (6*U.card+2*occurrences len+2*m+3)
      (extractedWitnessBudget v (Board U F).card r s)) t (sparseAssignmentParity q U F) := by
  obtain ⟨C,_,_,selector,correct⟩ := sparseCoverAndAssignmentSelectors U F (by omega) coverShape compiled
  have shape : 6*(v+v)+q+1 = 2*2^t := by omega
  exact witnessParity_negation_of_selector (by omega) shape
    (cb_sparseAssignmentVerifier U F) selector
    (fun X Y sat => correct X Y ((sparseAssignmentVerifier_iff U F X Y).mp sat))

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
