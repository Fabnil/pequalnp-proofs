import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.MinimalSyndromeExchange

/-- In characteristic two, replacing selected terms of a shortest column
sum by one column and some further terms cannot shorten it. -/
theorem selected_support_le {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (columns : ι → G) (cancel : ∀ x : G, x + x = 0)
    (basis removed extra : Finset ι) (column : ι)
    (hsubset : removed ⊆ basis)
    (hshort : ∀ l : List ι, (l.map columns).sum = ∑ i ∈ basis, columns i →
      basis.card ≤ l.length)
    (hcolumn : columns column = (∑ i ∈ removed, columns i) + ∑ i ∈ extra, columns i) :
    removed.card ≤ extra.card + 1 := by
  classical
  let replacement := (basis \ removed).toList ++ extra.toList ++ [column]
  have hsum : (replacement.map columns).sum = ∑ i ∈ basis, columns i := by
    simp only [replacement, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Finset.sum_map_toList]
    rw [hcolumn]
    calc
      _ = ((∑ i ∈ basis \ removed, columns i) + ∑ i ∈ removed, columns i) +
            ((∑ i ∈ extra, columns i) + ∑ i ∈ extra, columns i) := by ac_rfl
      _ = ∑ i ∈ basis, columns i := by rw [cancel, add_zero, Finset.sum_sdiff hsubset]
  have hlength := hshort replacement hsum
  simp only [replacement, List.length_append, Finset.length_toList,
    List.length_cons, List.length_nil, Nat.zero_add, Finset.card_sdiff_of_subset hsubset] at hlength
  have hcard := Finset.card_le_card hsubset
  omega

end PEqualNP.Research.MinimalSyndromeExchange

#print axioms PEqualNP.Research.MinimalSyndromeExchange.selected_support_le
