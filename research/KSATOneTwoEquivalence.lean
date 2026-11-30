import EncoderPolynomial
import ExactOptimizerConverse

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Search (KSAT)
open PEqualNP.PaddedClique
open PEqualNP.PaddedClique.RawCliqueGraph
open PEqualNP.PaddedClique.RawEdgeCompiler

theorem ksat3_in_PPoly_of_root_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoRootErrorOptimizers p) : KSAT 3 ∈ PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_root_error_optimizers opt
  exact ksat3_in_PPoly_of_clique_slices fixed rawEdgeSlice polynomial_rawEdgeSlice
    (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

/-- Polynomial rational approximations on this logarithmic-girth family exist
exactly when the project's 3-SAT language has polynomial Boolean circuits. -/
theorem ksat3_in_PPoly_iff_root_error_optimizers :
    KSAT 3 ∈ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoRootErrorOptimizers p :=
  ⟨root_error_optimizers_of_ksat3_in_PPoly, fun ⟨_, opt⟩ =>
    ksat3_in_PPoly_of_root_error_optimizers opt⟩

end PEqualNP.ResolutionCover.RationalSimulation
