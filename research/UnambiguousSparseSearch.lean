import UnambiguousSparseCover
import UnambiguousSearch

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.SparseTriples (Formula Board Satisfies occurrences slots board_card selected selected_solves)

variable {v m p r s : ℕ} {len : Fin m → ℕ}

def HasAtMostOneExtension (U : Finset (Fin v)) (F : Formula v m len) : Prop :=
  ∀ X Y Z, Satisfies U F X Y → Satisfies U F X Z → Y = Z

noncomputable def sparseCoverParity (p : ℕ) (U : Finset (Fin v)) (F : Formula v m len) :
    (Fin (6*(v+(Board U F).card)+p) → Bool) → Bool :=
  witnessParity p (sparseCoverVerifier U F)

theorem sparseCoverVerifier_unambiguous_iff (U : Finset (Fin v)) (F : Formula v m len) :
    Unambiguous (sparseCoverVerifier U F) ↔ HasAtMostOneExtension U F := by
  constructor
  · intro unique X
    exact (sparseCoverVerifier_atMostOne_iff U F X).mp (unique X)
  · intro unique X
    exact (sparseCoverVerifier_atMostOne_iff U F X).mpr (unique X)

theorem sparseCoverParity_negation_feasible_iff (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v+(Board U F).card) (shape : 6*(v+(Board U F).card)+p+1 = 2*2^r) :
    (∃ s, NegationComputes s r (sparseCoverParity p U F)) ↔ HasAtMostOneExtension U F :=
  (witnessParity_negation_feasible_iff positive shape).trans (sparseCoverVerifier_unambiguous_iff U F)

theorem exists_sparseCoverParity_critical_padding (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v) :
    ∃ p r : ℕ, 6*(v+(Board U F).card)+p+1 = 2*2^r ∧
      6*(v+(Board U F).card)+p < 84*v+72*occurrences len := by
  obtain ⟨p,r,shape,small⟩ := exists_critical_padding (m := v+(Board U F).card) (by omega)
  have boards := board_card U F
  unfold slots at boards
  exact ⟨p,r,shape,by omega⟩

/-- The extracted board word selects a perfect cover on each solvable
pin input. The original assignment uses fixed wires from those flags. -/
theorem sparseCoverAndAssignmentSelectors (U : Finset (Fin v)) (F : Formula v m len)
    (positive : 0 < v+(Board U F).card) (shape : 6*(v+(Board U F).card)+p+1 = 2*2^r)
    (compiled : NegationComputes s r (sparseCoverParity p U F)) :
    ∃ C : (Fin v → Bool) → Fin (Board U F).card → Bool,
      Cmp (Fin v) (Fin (Board U F).card) (extractedWitnessBudget v (Board U F).card r s) C ∧
      SelectsWitness (sparseCoverVerifier U F) C ∧
      Cmp (Fin v) (Fin v) (extractedWitnessBudget v (Board U F).card r s)
        (fun X i => C X (homeCycleIndex U F i)) ∧
      ∀ X Y, Satisfies U F X Y → (fun i => C X (homeCycleIndex U F i)) = Y := by
  obtain ⟨C,small,correct⟩ := witnessSelector_of_witnessParity_negationComputes positive shape compiled
  have wire := Cmp.comp small (Cmp.wire (homeCycleIndex U F))
  rw [Nat.add_zero] at wire
  refine ⟨C,small,correct,wire,?_⟩
  intro X Y sat
  let W := selected F sat
  let word := encodeSet (Board U F) W
  have valid : sparseCoverVerifier U F X word = true := sparseCoverVerifier_accepts_selected sat
  rw [correct X word valid,← coverAssignment_decodedSet]
  have solves := selected_solves F sat
  rw [show decodedSet (Board U F) word = W from decodedSet_encodeSet _ _ solves.1]
  exact coverAssignment_of_solves solves

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
