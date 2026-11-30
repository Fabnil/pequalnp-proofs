import CriticalCutEquivalence
import DropRankConsequences

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open PEqualNP.Outside.L_lib_823 (Cb)

/-- Superpolynomial cut complexity at feasible critical lengths. -/
def HasNoPolynomialCriticalCuts (f : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∀ p : Polynomial ℕ, ∃ n, n+1 = 2*2^n.log2 ∧
    f n (fun _ => false) = true ∧ f n (fun _ => true) = false ∧
    ¬ ParityReach (f n) (fun _ => false) (fun _ => true) ∧
    ∀ c, CriticalCut (f n) c → ¬ Cb (Fin n) (p.eval n) c

/-- An explicit lower bound for the parity-graph cuts is sufficient for
the nonuniform complexity separation. -/
theorem not_np_subset_ppoly_of_critical_cut_lower_bound {L : Language Bool} (member : L ∈ NP)
    (lower : HasNoPolynomialCriticalCuts (negationLanguageSlice L)) : ¬ NP ⊆ PPoly := by
  intro small
  obtain ⟨b,bounded⟩ := np_polynomial_negation_compilation small member
  let x : Polynomial ℕ := Polynomial.X
  let cap := (x+1)*((x+1)*6)+(x+1)*(2*(b+x)+3)+((x+1)*2+1)
  obtain ⟨n,shape,bottom,top,noPath,noCut⟩ := lower cap
  have feasible := (exists_negationComputes_iff_no_parity_path shape bottom top).mpr noPath
  obtain ⟨c,cut,compiled⟩ := criticalCut_of_negationComputes shape bottom top (bounded n feasible)
  apply noCut c cut (compiled.mono ?_)
  simp [cap,x,criticalCutCircuitBudget]
  exact Nat.log2_le_self n

theorem p_ne_np_of_critical_cut_lower_bound {L : Language Bool} (member : L ∈ NP)
    (lower : HasNoPolynomialCriticalCuts (negationLanguageSlice L)) : P ≠ NP := by
  intro equal
  apply not_np_subset_ppoly_of_critical_cut_lower_bound member lower
  rw [← equal]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator
