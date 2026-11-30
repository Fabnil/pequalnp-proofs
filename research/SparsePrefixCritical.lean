import SparseCriticalSearch
import SparsePrefixAccept

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.SparseTriples

/-- The added unit clause rules out a total satisfying selector. -/
theorem prefixAccept_no_totalSelector (n : ℕ) (tag : Fin (n + 1)) :
    ¬ ∃ f : (Fin (PrefixExample.variableCount n) → Bool) →
        Fin (PrefixExample.variableCount n) → Bool,
      ∀ X, Satisfies (PrefixExample.pins n) (prefixAcceptFormula n tag) X (f X) := by
  rintro ⟨f, selects⟩
  have accept := (satisfies_prefixAccept_iff n tag _ _).mp (selects (fun _ => false))
  exact Bool.noConfusion accept.1

/-- This family has linear critical arity and an exact minimum NOT count
although every pin input with a false tag lacks a solution. -/
theorem prefixAccept_critical_minimum (n : ℕ) (tag : Fin (n + 1)) :
    ∃ p r : ℕ, let m := PrefixExample.variableCount n + (prefixAcceptBoard n tag).card
      6*m+p+1 = 2*2^r ∧ 6*m+p < 672*n+528 ∧
        IsLeast
          {t : ℕ | ∃ s, NegationComputes s t
            (sparseCoverParity p (PrefixExample.pins n) (prefixAcceptFormula n tag))} r := by
  have positive : 0 < PrefixExample.variableCount n + (prefixAcceptBoard n tag).card := by
    unfold PrefixExample.variableCount
    omega
  obtain ⟨p, r, shape, small⟩ := exists_critical_padding positive
  have board := prefixAcceptBoard_card_le n tag
  refine ⟨p, r, shape, ?_, sparseCoverParity_negation_minimum _ _ positive shape ?_⟩
  · refine small.trans_le ?_
    have variable_count : PrefixExample.variableCount n = 2*n+2 := by
      unfold PrefixExample.variableCount
      omega
    omega
  · intro X Y Z left right
    exact ((satisfies_prefixAccept_iff n tag X Y).mp left).2.trans
      ((satisfies_prefixAccept_iff n tag X Z).mp right).2.symm

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
