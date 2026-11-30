import TriplePrefixLower
import TriplePrefixUpper
import TripleBudgetLower

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open PEqualNP.Search (KSAT)

/-- The one-third profile on the linear padding of a single fixed
3-SAT prefix family characterizes polynomial circuits for NP. -/
theorem exists_ksat3_checkpoint_triple_family :
    ∃ (b g : Polynomial ℕ)
      (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool),
      (∀ n, ChecksWitness (g.eval n) (V n)) ∧
      (∀ n (x : Fin n → Bool), List.ofFn x ∈ KSAT 3 ↔ ∃ w, V n x w = true) ∧
      (NP ⊆ PPoly ↔ PolynomialPrefixTriples V) := by
  obtain ⟨b,g,V,check,spec,_⟩ := exists_ksat3_checkpoint_family
  refine ⟨b,g,V,check,spec,fun small => polynomialPrefixTriples_of_np_subset_ppoly small V check,?_⟩
  intro triples
  have fit := in_PPoly_of_prefix_triples V check spec triples
  exact np_subset_ppoly_iff_polynomialCheckpointCompletions.mpr
    (ksat3_in_ppoly_iff_polynomialCheckpointCompletions.mp fit)

theorem p_ne_np_of_no_polynomial_prefix_triples {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (lower : ¬ PolynomialPrefixTriples V) : P ≠ NP := by
  intro equality
  apply lower
  apply polynomialPrefixTriples_of_np_subset_ppoly _ V check
  rw [← equality]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
