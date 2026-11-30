import CodeBoardGap
import ConnectedGapTransfer
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open ConnectedGap

/-- The optimizer equivalence already holds on connected incidence graphs. -/
theorem np_subset_pPoly_iff_connected_error_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoConnectedErrorOptimizers p := by
  refine ⟨connected_error_optimizers_of_np_subset_pPoly, ?_⟩
  rintro ⟨p, opt⟩
  exact np_subset_pPoly_of_connected_error_optimizers opt encodingRows encodingGates
    (code_clique_gap_encodings_with HasSpareComponents occurrence_has_spare_components)

theorem p_ne_np_of_no_connected_error_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoConnectedErrorOptimizers p) : P ≠ NP := by
  intro equal
  have inclusion : NP ⊆ PPoly := equal ▸ PEqualNP.CircuitLowerBounds.L006
  obtain ⟨p, opt⟩ := np_subset_pPoly_iff_connected_error_optimizers.mp inclusion
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
