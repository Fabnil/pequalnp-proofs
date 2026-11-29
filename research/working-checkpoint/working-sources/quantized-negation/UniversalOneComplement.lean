import RealNegationCollapse
import OneComplementPrecision

namespace PEqualNP.ResolutionCover.InternalNot

open MonotoneReal (binary)
open scoped BigOperators

/-- The sharp universal output alphabet for a single real complement. -/
theorem one_complement_universal_iff (n K : ℕ) :
    (∀ F : (Fin n → Bool) → ℝ, ∃ (s : ℕ) (C : Circuit (Fin n) s) (A : Finset ℝ),
      C.notGates.card = 1 ∧ C.nonlinearGates.card ≤ 1 ∧ A.card ≤ K ∧
      (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x g, g ∈ C.notGates → eval C (binary x) g ∈ A) ∧
      ∀ x, eval C (binary x) C.output = F x) ↔ n+1 ≤ K := by
  constructor
  · intro universal
    let F : (Fin n → Bool) → ℝ := fun x => -(∑ i, binary x i)
    obtain ⟨_,C,A,one,_,small,_,allowed,exactValue⟩ := universal F
    obtain ⟨g,sole⟩ := Finset.card_eq_one.mp one
    have neg : g ∈ C.notGates := by rw [sole]; exact Finset.mem_singleton_self g
    exact (negative_hamming_needs_levels C g sole A
      (fun x => allowed x g neg) exactValue).trans small
  · intro allowed F
    obtain ⟨C,A,one,gates,small,bounded,values,correct⟩ := real_negation_collapse F
    exact ⟨_,C,A,one,gates.le,small.trans allowed,bounded,values,correct⟩

end PEqualNP.ResolutionCover.InternalNot
