import FreezeSumNegation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PerfectCover (Triple perfectCNF)
open ExplicitReal
open Polytope (point weightedScore)
open scoped BigOperators

/-- A circuit may depend on the board and on its fixed total input weight. -/
def OneTwoFixedSumMonotoneOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∀ k : ℕ, k ≤ 2*B.card →
      ∃ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ),
        DescriptionBound C (p.eval B.card) ∧ C.notGates = ∅ ∧ 1024*ε ≤ B.card ∧
        ∀ w, (∀ t, w t = 1 ∨ w t = 2) → (∑ t, w t) = (k : ℝ) →
          (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output + ε) ∧
          ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b) + ε

/-- The single inversion can be frozen when the total weight is prescribed.
Under polynomial Boolean circuits for NP, each such slice admits an exact
optimizer using only monotone gates. -/
theorem fixed_sum_optimizers_of_np_subset_pPoly (small : NP ⊆ PPoly) :
    ∃ p : Polynomial ℕ, OneTwoFixedSumMonotoneOptimizers p := by
  obtain ⟨p,optimizes⟩ := exact_optimizers_of_ksat3_in_PPoly (small L032.1)
  let budget : Polynomial ℕ := oneSumNegationBudget p + 2*Polynomial.X+1
  refine ⟨budget,?_⟩
  intro B degree possible k kBound
  obtain ⟨s,C,cost,correct⟩ := optimizes B degree possible
  obtain ⟨r,D,desc,one,output⟩ := exists_single_sum_negation_circuit C cost
  obtain ⟨E,zero,size,frozen⟩ := exists_freeze_sum_negation D desc one k
  have bound : GlobalSumNegation.prefixBudget (Fintype.card ↥B) + 7*p.eval B.card + k+1 ≤
      budget.eval B.card := by
    simp [budget, oneSumNegationBudget, GlobalSumNegation.prefixBudget]
    omega
  refine ⟨r,E,0,descriptionBound_le size bound,zero,by norm_num,?_⟩
  intro w allowed total
  simpa only [frozen w total, output w] using correct w allowed

theorem p_ne_np_of_no_fixed_sum_monotone_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoFixedSumMonotoneOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p,opt⟩ := fixed_sum_optimizers_of_np_subset_pPoly small
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
