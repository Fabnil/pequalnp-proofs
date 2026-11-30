import SparseCriticalSearch
import SparsePromiseCmp

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cmp)
open PEqualNP.SparseTriples

variable {v m k p r s : ℕ} {len : Fin m → ℕ}

/-- A circuit selecting assignments where they exist gives a circuit for
the corresponding canonical covers with the original linear overhead. -/
theorem sparseListOn_of_assignmentSelector (U : Finset (Fin v)) (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (compiled : Cmp (Fin v) (Fin v) k f)
    (correct : SelectsWitness (sparseAssignmentVerifier U F) f) :
    SparseListOn U F {X | ∃ Y, Satisfies U F X Y} f (k+6*slots v len) := by
  obtain ⟨C,fit,tap,hasValue⟩ := bitCircuit_of_cmp compiled
  refine bits_to_sparse_on (fun X hx => ?_) ⟨C,fit,tap,fun X _ => hasValue X⟩
  obtain ⟨Y,sat⟩ := hx
  have selected := correct X Y ((sparseAssignmentVerifier_iff U F X Y).mpr sat)
  rwa [selected]

/-- Transfer a compiled critical assignment function to the cover word on
every solvable pin input. The circuit is defined on all pin inputs. -/
theorem sparseListOn_of_assignmentParity (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v) (shape : 12*v+p+1 = 2*2^r)
    (compiled : NegationComputes s r (sparseAssignmentParity p U F)) :
    ∃ f : (Fin v → Bool) → Fin v → Bool,
      SparseListOn U F {X | ∃ Y, Satisfies U F X Y} f
        (extractedWitnessBudget v v r s+6*slots v len) := by
  have padded : 6*(v+v)+p+1 = 2*2^r := by omega
  obtain ⟨f, fit, correct⟩ :=
    witnessSelector_of_witnessParity_negationComputes (by omega) padded compiled
  exact ⟨f,sparseListOn_of_assignmentSelector U F fit correct⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
