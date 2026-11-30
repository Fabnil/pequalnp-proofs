import CheckpointComplexity
import NPWitnessFamily

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP L032)
open PEqualNP.Search (KSAT)

/-- Polynomial-size critical completion of the two-checkpoint promise
is equivalent to polynomial circuits for all of NP. -/
theorem np_subset_ppoly_iff_polynomialCheckpointCompletions :
    NP ⊆ PPoly ↔ PolynomialCheckpointCompletions := by
  refine ⟨polynomialCheckpointCompletions_of_np_subset_ppoly, fun fit L member => ?_⟩
  obtain ⟨b, g, V, compiled, spec⟩ := exists_polynomial_witness_verifiers member
  exact in_PPoly_of_checkpoint_completions fit V compiled spec

theorem ksat3_in_ppoly_iff_polynomialCheckpointCompletions :
    KSAT 3 ∈ PPoly ↔ PolynomialCheckpointCompletions := by
  refine ⟨fun ⟨q, fit⟩ => polynomialCheckpointCompletions_of_ksat fit, fun fit => ?_⟩
  exact (np_subset_ppoly_iff_polynomialCheckpointCompletions.mpr fit) L032.1

/-- The completion question can be restricted to the prefix queries of
one polynomial-size verifier family for 3-SAT. -/
theorem exists_ksat3_checkpoint_family :
    ∃ (b g : Polynomial ℕ)
      (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool),
      (∀ n, ChecksWitness (g.eval n) (V n)) ∧
      (∀ n (x : Fin n → Bool), List.ofFn x ∈ KSAT 3 ↔ ∃ w, V n x w = true) ∧
      (NP ⊆ PPoly ↔ PolynomialPrefixCompletions V) := by
  obtain ⟨b, g, V, check, spec⟩ := exists_polynomial_witness_verifiers L032.1
  refine ⟨b, g, V, check, spec, ?_⟩
  constructor
  · intro small
    exact polynomialPrefixCompletions_of_checkpoint_completions
      (polynomialCheckpointCompletions_of_np_subset_ppoly small) V check
  · intro fit
    have small := in_PPoly_of_prefix_completions V check spec fit
    exact np_subset_ppoly_iff_polynomialCheckpointCompletions.mpr
      (ksat3_in_ppoly_iff_polynomialCheckpointCompletions.mp small)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
