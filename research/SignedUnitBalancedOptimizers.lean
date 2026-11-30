import BalancedMaxAffineOptimizer
import SharedMinusToUnitAffine

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Search (KSAT)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open ScaledMaxPlus
open Polynomial

/-- Only addition and binary maximum are needed, with constants in
`{-1, 0, 1}` and at most one gate labelled `-1`. -/
def OneTwoBalancedSharedMinusOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ), s≤p.eval B.card ∧ SharedMinusUnit C ∧
      1024*ε≤B.card ∧ ApproximatesBalanced B (fun w => eval C w C.output) ε

theorem exact_balanced_shared_minus_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : Circuit ↥B s), s≤p.eval B.card ∧ SharedMinusUnit C ∧
        ApproximatesBalanced B (fun w => eval C w C.output) 0 := by
  obtain ⟨p, optimizes⟩ := exact_balanced_integral_unit_optimizers_of_ksat3_in_PPoly small
  let q : Polynomial ℕ := 2*p+4*X+7
  refine ⟨q,?_⟩
  intro B degree possible
  obtain ⟨s,C,binary,integral,desc,correct⟩ := optimizes B degree possible
  obtain ⟨t,D,budget,shape,reads⟩ := exists_shared_minus_of_binary_max_affine C
    (B.card+B.card/2+2) binary integral
  have size : t≤q.eval B.card := by
    have stages := desc.gates
    simp only [q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    omega
  refine ⟨t,D,size,shape,?_⟩
  intro w legal
  simpa only [← reads w] using correct w legal

theorem np_subset_pPoly_iff_balanced_shared_minus_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoBalancedSharedMinusOptimizers p := by
  constructor
  · intro small
    obtain ⟨p,exacts⟩ := exact_balanced_shared_minus_optimizers_of_ksat3_in_PPoly (small L032.1)
    refine ⟨p,?_⟩
    intro B _ _ _ degree possible
    obtain ⟨s,C,size,shape,correct⟩ := exacts B degree possible
    exact ⟨s,C,0,size,shape,by norm_num,correct⟩
  · rintro ⟨p,optimizers⟩
    apply np_subset_pPoly_iff_balanced_max_affine_optimizers.mpr
    let q : Polynomial ℕ := 3*p+1
    refine ⟨q,?_⟩
    intro B connected girth even degree possible
    obtain ⟨s,C,ε,budget,shape,radius,approx⟩ := optimizers B connected girth even degree possible
    obtain ⟨D,binary,desc,reads⟩ := exists_unit_affine_of_shared_minus C shape
    have size : 3*s+1≤q.eval B.card := by
      simp only [q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
      omega
    refine ⟨s,D,ε,binary,ExplicitReal.descriptionBound_le desc size,radius,?_⟩
    intro w legal
    simpa only [← reads w] using approx w legal

theorem p_ne_np_of_no_balanced_shared_minus_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoBalancedSharedMinusOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p,optimizer⟩ := np_subset_pPoly_iff_balanced_shared_minus_optimizers.mp small
  exact absent p optimizer

end PEqualNP.ResolutionCover.RationalSimulation
