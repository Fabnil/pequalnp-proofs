import DropRankEnvelope
import PEqualNP.CircuitLowerBounds.L006
import PEqualNP.Library.L032

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP P L032)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Search (KSAT)

/-- One polynomial works at all lengths where a feasible bounded-NOT
circuit exists. The witnesses can have arbitrarily many gates. -/
theorem polynomial_negation_compilation_of_ksat {f : (n : ℕ) → (Fin n → Bool) → Bool}
    (small : KSAT 3 ∈ PPoly) {p : Polynomial ℕ}
    (source : ∀ n, Cb (Fin n) (p.eval n) (f n)) :
    ∃ b : Polynomial ℕ, ∀ n, (∃ s, NegationComputes s n.log2 (f n)) →
      NegationComputes (b.eval n) n.log2 (f n) := by
  obtain ⟨q,decision⟩ := small
  exact ⟨dropRankGatePolynomial p q,fun n existsAtLength =>
    (negation_compiles_one_below_fischer_of_ksat decision (source n) existsAtLength).mono
      (dropRankGateBudget_le p q n)⟩

noncomputable def negationLanguageSlice (L : Language Bool) (n : ℕ) (X : Fin n → Bool) : Bool :=
  @decide (List.ofFn X ∈ L) (Classical.propDecidable _)

/-- Under NP ⊆ P/poly, an NP language has polynomial total size at the
reduced NOT budget at each length where that budget is feasible. -/
theorem np_polynomial_negation_compilation (small : NP ⊆ PPoly) {L : Language Bool}
    (member : L ∈ NP) :
    ∃ b : Polynomial ℕ, ∀ n, (∃ s, NegationComputes s n.log2 (negationLanguageSlice L n)) →
      NegationComputes (b.eval n) n.log2 (negationLanguageSlice L n) := by
  obtain ⟨p,circuits⟩ := small member
  apply polynomial_negation_compilation_of_ksat (p := 2*p+1) (small L032.1)
  intro n
  obtain ⟨f,correct,gates⟩ := (L019 p.eval L).mp circuits n
  apply Cb.congr (show Cb (Fin n) ((2*p+1).eval n) f from by
    simpa using cb_of_hasCircuitSize gates)
  intro X
  have yes : negationLanguageSlice L n X = true ↔ List.ofFn X ∈ L := by
    simp [negationLanguageSlice]
  exact Bool.eq_iff_iff.mpr ((correct X).trans yes.symm)

/-- A superpolynomial gate lower bound on feasible slices of an NP
language at the reduced NOT budget separates NP from P/poly. -/
theorem not_np_subset_ppoly_of_feasible_negation_lower_bound {L : Language Bool} (member : L ∈ NP)
    (lower : ∀ b : Polynomial ℕ, ∃ n,
      (∃ s, NegationComputes s n.log2 (negationLanguageSlice L n)) ∧
      ¬ NegationComputes (b.eval n) n.log2 (negationLanguageSlice L n)) :
    ¬ NP ⊆ PPoly := by
  intro small
  obtain ⟨b,bounded⟩ := np_polynomial_negation_compilation small member
  obtain ⟨n,feasible,impossible⟩ := lower b
  exact impossible (bounded n feasible)

theorem p_ne_np_of_feasible_negation_lower_bound {L : Language Bool} (member : L ∈ NP)
    (lower : ∀ b : Polynomial ℕ, ∃ n,
      (∃ s, NegationComputes s n.log2 (negationLanguageSlice L n)) ∧
      ¬ NegationComputes (b.eval n) n.log2 (negationLanguageSlice L n)) : P ≠ NP := by
  intro equal
  apply not_np_subset_ppoly_of_feasible_negation_lower_bound member lower
  rw [← equal]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator
