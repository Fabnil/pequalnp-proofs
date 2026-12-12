import Mathlib

open scoped BigOperators

namespace QuotientRepairExtraction

/-- The zero-sum property at length `D` yields a strict length bound
for a subcollection with the same sum. Sets contain the indices of
terms, so the terms can have repeated values. -/
theorem compact_sum {I G : Type*} [DecidableEq I] [AddCommMonoid G]
    (D : ℕ) (f : I → G)
    (zeroSum : ∀ s : Finset I, D ≤ s.card →
      ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, f i) = 0)
    (s : Finset I) :
    ∃ t ⊆ s, t.card < D ∧ (∑ i ∈ t, f i) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases short : s.card < D
    · exact ⟨s, Finset.Subset.refl _, short, rfl⟩
    · obtain ⟨z, hz, hne, hsum⟩ := zeroSum s (Nat.le_of_not_gt short)
      have hproper : s \ z ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨i, hi⟩ := hne
        have hmem : i ∈ s \ z := by rw [heq]; exact hz hi
        exact (Finset.mem_sdiff.mp hmem).2 hi
      obtain ⟨t, ht, hsmall, htsum⟩ := ih (s \ z) hproper
      refine ⟨t, ht.trans Finset.sdiff_subset, hsmall, ?_⟩
      rw [htsum]
      simpa [hsum] using (Finset.sum_sdiff (f := f) hz)

/-- The selected terms realize the exact quotient residue. In a Boolean
repair, `legal` includes only addresses whose actual flip signs are
permitted. Selection does not duplicate a row or change its sign. -/
theorem compact_residue {I A G : Type*} [DecidableEq I]
    [AddCommMonoid A] [AddCommMonoid G]
    (D : ℕ) (proj : A →+ G) (flip : I → A) (legal : Finset I)
    (zeroSum : ∀ s : Finset I, D ≤ s.card →
      ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, proj (flip i)) = 0) :
    ∃ selected ⊆ legal, selected.card < D ∧
      proj (∑ i ∈ selected, flip i) = proj (∑ i ∈ legal, flip i) := by
  obtain ⟨selected, hsub, hsize, hsum⟩ :=
    compact_sum D (fun i => proj (flip i)) zeroSum legal
  exact ⟨selected, hsub, hsize, by simpa only [map_sum] using hsum⟩

end QuotientRepairExtraction
