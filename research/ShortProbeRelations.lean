import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Abel

namespace PEqualNP.CircuitLowerBounds.ShortProbeRelations

open scoped BigOperators symmDiff

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

private theorem sum_symmDiff (a b : Finset I) (f : I → G) (orderTwo : ∀ i, f i + f i = 0) :
    (∑ i ∈ a ∆ b, f i) = (∑ i ∈ a, f i) + (∑ i ∈ b, f i) := by
  have first : (∑ i ∈ a \ b, f i) + (∑ i ∈ a ∩ b, f i) = ∑ i ∈ a, f i := by
    have remove : a \ (a ∩ b) = a \ b := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    simpa only [remove] using (Finset.sum_sdiff (f := f) (Finset.inter_subset_left : a ∩ b ⊆ a))
  have second : (∑ i ∈ b \ a, f i) + (∑ i ∈ a ∩ b, f i) = ∑ i ∈ b, f i := by
    have remove : b \ (a ∩ b) = b \ a := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    simpa only [remove] using (Finset.sum_sdiff (f := f) (Finset.inter_subset_right : a ∩ b ⊆ b))
  have cancels : (∑ i ∈ a ∩ b, f i) + (∑ i ∈ a ∩ b, f i) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [orderTwo, Finset.sum_const_zero]
  have hdisjoint : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [Finset.symmDiff_def, Finset.sum_union hdisjoint, ← first, ← second]
  calc
    _ = (∑ i ∈ a \ b, f i) + (∑ i ∈ b \ a, f i) +
        ((∑ i ∈ a ∩ b, f i) + (∑ i ∈ a ∩ b, f i)) := by rw [cancels, add_zero]
    _ = _ := by abel

private theorem card_symmDiff_le (a b : Finset I) : (a ∆ b).card ≤ a.card + b.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le a b)

/-- If no nonempty combination of at most three times the individual support
    budget vanishes, all three-way relations lift to the supports themselves. -/
theorem triangle_of_short_representations (f : I → G) (orderTwo : ∀ i, f i + f i = 0)
    (k : ℕ) (no_short_relation : ∀ a : Finset I, a.card ≤ 3*k →
      (∑ i ∈ a, f i) = 0 → a = ∅)
    (a b c : Finset I) (ha : a.card ≤ k) (hb : b.card ≤ k) (hc : c.card ≤ k)
    (relation : (∑ i ∈ a, f i) + (∑ i ∈ b, f i) = ∑ i ∈ c, f i) :
    a ∆ b = c := by
  apply Finset.symmDiff_eq_empty.mp
  apply no_short_relation
  · calc
      _ ≤ (a ∆ b).card + c.card := card_symmDiff_le _ _
      _ ≤ a.card + b.card + c.card := Nat.add_le_add_right (card_symmDiff_le _ _) _
      _ ≤ 3*k := by omega
  · rw [sum_symmDiff _ _ _ orderTwo, sum_symmDiff _ _ _ orderTwo, relation,
      ← Finset.sum_add_distrib]
    simp only [orderTwo, Finset.sum_const_zero]

end PEqualNP.CircuitLowerBounds.ShortProbeRelations
