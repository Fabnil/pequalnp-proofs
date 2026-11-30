import PerfectCoverPolytopes

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples

variable {v m : ℕ} {len : Fin m → ℕ}

private def earlierTrue (F : Formula v m len) (h : Fin m) (j : Fin (len h))
    (Y : Fin v → Bool) : Prop :=
  ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (Y (F h k).1) = true

-- This extends the same prefix test to assignments that fail the clause.
private def clauseTest (F : Formula v m len) (h : Fin m) (j a : Fin (len h))
    (bit : Bool) (Y : Fin v → Bool) : Prop :=
  bit = Y (F h j).1 ∧
    if 0 < j.val ∧ a.val = j.val then earlierTrue F h j Y else ¬ earlierTrue F h j Y

private theorem clauseTest_congr (F : Formula v m len) (h : Fin m)
    (j a : Fin (len h)) (bit : Bool) {Y Z : Fin v → Bool}
    (same : ∀ k : Fin (len h), Y (F h k).1 = Z (F h k).1) :
    clauseTest F h j a bit Y ↔ clauseTest F h j a bit Z := by
  have hasEarlier : earlierTrue F h j Y ↔ earlierTrue F h j Z := by
    constructor
    · rintro ⟨k, before, hit⟩
      exact ⟨k, before, by rwa [← same k]⟩
    · rintro ⟨k, before, hit⟩
      exact ⟨k, before, by rwa [same k]⟩
  simp only [clauseTest, same j, hasEarlier]

private def LocalFlag (F : Formula v m len) (flag : (Fin v → Bool) → Bool) : Prop :=
  (∃ i : Fin v, ∀ Y Z, Y i = Z i → flag Y = flag Z) ∨
  (∃ h : Fin m, ∀ Y Z, (∀ j : Fin (len h), Y (F h j).1 = Z (F h j).1) → flag Y = flag Z)

private theorem exists_canonicalFlag (F : Formula v m len) (X : Fin v → Bool)
    (r : Fin (count ∅ F)) :
    ∃ flag : (Fin v → Bool) → Bool, LocalFlag F flag ∧
      ∀ Y (sat : SparseTriples.Satisfies ∅ F X Y),
        flag Y = decide (r ∈ toIndex ∅ F (selected F sat)) := by
  classical
  rcases mem_board.mp (enum ∅ F r).property with ⟨s, bit, row⟩ | ⟨i, input, bit, _, row⟩ |
    ⟨h, j, a, bit, allowed, row⟩
  · refine ⟨fun Y => decide (bit = Y (owner F s)), Or.inl ⟨owner F s, ?_⟩, ?_⟩
    · intro Y Z same
      simp only [same]
    · intro Y sat
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, mem_toIndex, row]
      exact (selected_cycle_mem F sat s bit).symm
  · refine ⟨fun Y => decide (input = X i ∧ bit = Y i), Or.inl ⟨i, ?_⟩, ?_⟩
    · intro Y Z same
      simp only [same]
    · intro Y sat
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, mem_toIndex, row]
      exact (selected_pin_mem F sat i input bit).symm
  · refine ⟨fun Y => decide (clauseTest F h j a bit Y), Or.inr ⟨h, ?_⟩, ?_⟩
    · intro Y Z same
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using clauseTest_congr F h j a bit same
    · intro Y sat
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, mem_toIndex, row]
      exact (selected_clause_mem F sat h j a bit allowed).symm

/-- An unpinned row flag, extended to all assignments with the auxiliary input
held fixed. For satisfying assignments it is the flag of the canonical cover. -/
noncomputable def canonicalFlag (F : Formula v m len) (X : Fin v → Bool)
    (r : Fin (count ∅ F)) : (Fin v → Bool) → Bool :=
  Classical.choose (exists_canonicalFlag F X r)

theorem canonicalFlag_eq_decide_toIndex (F : Formula v m len) {X Y : Fin v → Bool}
    (r : Fin (count ∅ F)) (sat : SparseTriples.Satisfies ∅ F X Y) :
    canonicalFlag F X r Y = decide (r ∈ toIndex ∅ F (selected F sat)) :=
  (Classical.choose_spec (exists_canonicalFlag F X r)).2 Y sat

/-- Each enumerated row reads one assignment variable or variables from one
clause. This statement holds on all assignments. -/
theorem canonicalFlag_locality (F : Formula v m len) (X : Fin v → Bool)
    (r : Fin (count ∅ F)) :
    (∃ i : Fin v, ∀ Y Z, Y i = Z i → canonicalFlag F X r Y = canonicalFlag F X r Z) ∨
    (∃ h : Fin m, ∀ Y Z, (∀ j : Fin (len h), Y (F h j).1 = Z (F h j).1) →
      canonicalFlag F X r Y = canonicalFlag F X r Z) :=
  (Classical.choose_spec (exists_canonicalFlag F X r)).1

end PEqualNP.SparseDegree
