import PolynomialCliqueTransfer
import PaddedFormula
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.PaddedClique

open PEqualNP.Search (CNF IsKCNF KSAT encodeCNF)
open PEqualNP.Outside.L_lib_823
open PEqualNP.MonotoneMatching (Edge IsClique)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.ResolutionCover.BinaryWeights (cliqueDecision cliqueDecision_true)
open PEqualNP.ResolutionCover.RationalSimulation

def graphAtWidth (decode : List Bool → Option CNF) (n : ℕ) (x : Fin n → Bool) :
    Edge ((n+2)*3) → Bool :=
  graph ((decode (List.ofFn x)).getD [[]])

theorem graphAtWidth_correct (decode : List Bool → Option CNF)
    (spec : ∀ word φ, decode word = some φ ↔ encodeCNF φ = word ∧ IsKCNF 3 φ)
    {n : ℕ} (x : Fin n → Bool) :
    cliqueDecision (quota (n+2)) (graphAtWidth decode n x) = true ↔ List.ofFn x ∈ KSAT 3 := by
  rw [cliqueDecision_true]
  have correctAt (word : List Bool) (m : ℕ) (length : word.length=m) :
      (∃ S : Fin ((m+2)*3) → Bool,
        IsClique (quota (m+2)) (graph ((decode word).getD [[]])) S) ↔ word ∈ KSAT 3 := by
    subst m
    exact (ksat3_iff_graphOfDecoding decode spec word).symm
  exact correctAt (List.ofFn x) n List.length_ofFn

/-- Assemble the fixed quota circuit with a multi-output encoder at each
source length. The output graph has 3(n+2) vertices; no quota mux is needed. -/
theorem ksat3_in_PPoly_of_clique_slices {a b : Polynomial ℕ}
    (fixed : ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k))
    (encode : (n : ℕ) → (Fin n → Bool) → Edge ((n+2)*3) → Bool)
    (encoder : ∀ n, Cmp (Fin n) (Edge ((n+2)*3)) (a.eval n) (encode n))
    (correct : ∀ n x, cliqueDecision (quota (n+2)) (encode n x) = true ↔ List.ofFn x ∈ KSAT 3) :
    KSAT 3 ∈ PPoly := by
  let v : Polynomial ℕ := (Polynomial.X+2)*3
  refine ⟨a+b.comp v+1, (L019 _ (KSAT 3)).mpr ?_⟩
  intro n
  refine ⟨fun x => cliqueDecision (quota (n+2)) (encode n x), correct n, ?_⟩
  have decision := Cb.comp (encoder n) (fixed _ (quota (n+2)))
  simpa [v, Polynomial.eval_comp, Polynomial.eval_mul] using
    hasCircuitSize_of_bit_taps (m:=n) id decision

theorem ksat3_in_PPoly_of_graph_circuits {a p : Polynomial ℕ}
    (opt : OneTwoOptimizers p)
    (encode : (n : ℕ) → (Fin n → Bool) → Edge ((n+2)*3) → Bool)
    (encoder : ∀ n, Cmp (Fin n) (Edge ((n+2)*3)) (a.eval n) (encode n))
    (correct : ∀ n x, cliqueDecision (quota (n+2)) (encode n x) = true ↔ List.ofFn x ∈ KSAT 3) :
    KSAT 3 ∈ PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_optimizers opt
  exact ksat3_in_PPoly_of_clique_slices fixed encode encoder correct

end PEqualNP.PaddedClique
