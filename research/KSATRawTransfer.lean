import KSATCliqueCircuits
import RawCliqueGraph
import AmplifiedCliqueTransfer
import ClassBridge

namespace PEqualNP.PaddedClique.RawCliqueGraph

open PEqualNP.Search (KSAT)
open PEqualNP.Outside.L_lib_823
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP NPHard)
open PEqualNP.ResolutionCover.BinaryWeights (cliqueDecision cliqueDecision_true)
open PEqualNP.ResolutionCover.RationalSimulation

def edgeMaskAtWidth (word : List Bool) (n : ℕ) (length : word.length=n) :
    Edge ((n+2)*3) → Bool :=
  length ▸ edgeMask word

theorem edgeMaskAtWidth_correct (word : List Bool) (n : ℕ) (length : word.length=n) :
    cliqueDecision (quota (n+2)) (edgeMaskAtWidth word n length) = true ↔ word ∈ KSAT 3 := by
  subst n
  rw [cliqueDecision_true]
  exact (ksat3_iff_edgeMask word).symm

def rawEdgeSlice (n : ℕ) (x : Fin n → Bool) : Edge ((n+2)*3) → Bool :=
  edgeMaskAtWidth (List.ofFn x) n List.length_ofFn

theorem np_subset_pPoly_of_root_optimizers_and_encoder {a p : Polynomial ℕ}
    (hard : NPHard (KSAT 3)) (opt : OneTwoRootErrorOptimizers p)
    (encoder : ∀ n, Cmp (Fin n) (Edge ((n+2)*3)) (a.eval n) (rawEdgeSlice n)) :
    NP ⊆ PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_root_error_optimizers opt
  apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard hard
  exact ksat3_in_PPoly_of_clique_slices fixed rawEdgeSlice encoder
    (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

end PEqualNP.PaddedClique.RawCliqueGraph
