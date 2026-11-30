import NPFromOptimizers
import KSATOneTwoEquivalence
import PEqualNP.CircuitLowerBounds.L006

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP L032)

theorem np_subset_pPoly_iff_root_error_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoRootErrorOptimizers p :=
  ⟨fun h => root_error_optimizers_of_ksat3_in_PPoly (h L032.1),
    fun ⟨_, opt⟩ => np_subset_pPoly_of_root_error_optimizers opt⟩

theorem p_ne_np_of_no_root_error_optimizers
    (none : ∀ p : Polynomial ℕ, ¬ OneTwoRootErrorOptimizers p) : P ≠ NP := by
  intro equal
  have inclusion : NP ⊆ PPoly := by
    rw [← equal]
    exact PEqualNP.CircuitLowerBounds.L006
  obtain ⟨p, opt⟩ := np_subset_pPoly_iff_root_error_optimizers.mp inclusion
  exact none p opt

end PEqualNP.ResolutionCover.RationalSimulation
