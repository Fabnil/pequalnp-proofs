import EncoderPolynomial
import PEqualNP.Library.L032

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Library (NP L032)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.PaddedClique.RawCliqueGraph (np_subset_pPoly_of_root_optimizers_and_encoder)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)

/-- Polynomial rational approximations with square-root additive error
on the logarithmic-girth board family imply polynomial circuits for all of NP. -/
theorem np_subset_pPoly_of_root_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoRootErrorOptimizers p) : NP ⊆ PPoly :=
  np_subset_pPoly_of_root_optimizers_and_encoder L032.2 opt polynomial_rawEdgeSlice

end PEqualNP.ResolutionCover.RationalSimulation
