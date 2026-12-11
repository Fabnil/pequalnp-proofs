import Mathlib

namespace PEqualNP.Research.OrderedSuffixDifference

/-- A Boolean row with a uniform nonzero difference across two suffixes
uses both Boolean values above every raw prefix. If the word is ordered,
no two raw prefixes can then share their earlier output prefix. -/
theorem card_le_of_uniform_suffix_difference {K S : Type*} [Field K] {n m : ℕ}
    (outputHead : Fin n → Fin m) (row : Fin n → S → K) (left right : S) (δ : K)
    (nonzero : δ ≠ 0) (difference : ∀ a, row a right - row a left = δ)
    (boolean : ∀ a z, row a z = 0 ∨ row a z = 1)
    (ordered : ∀ a b, a < b → outputHead a = outputHead b →
      ∀ x y, row a x = 1 → row b y = 1) :
    n ≤ m := by
  have both (a : Fin n) : (∃ z, row a z = 0) ∧ (∃ z, row a z = 1) := by
    rcases boolean a left with zeroL | oneL <;> rcases boolean a right with zeroR | oneR
    · exact (nonzero (by simpa [zeroL, zeroR] using (difference a).symm)).elim
    · exact ⟨⟨left, zeroL⟩, ⟨right, oneR⟩⟩
    · exact ⟨⟨right, zeroR⟩, ⟨left, oneL⟩⟩
    · exact (nonzero (by simpa [oneL, oneR] using (difference a).symm)).elim
  have injective : Function.Injective outputHead := by
    intro a b equalPrefix
    rcases lt_trichotomy a b with before | equal | after
    · obtain ⟨x, hx⟩ := (both a).2
      obtain ⟨y, hy⟩ := (both b).1
      exact (zero_ne_one (hy.symm.trans (ordered a b before equalPrefix x y hx))).elim
    · exact equal
    · obtain ⟨x, hx⟩ := (both b).2
      obtain ⟨y, hy⟩ := (both a).1
      exact (zero_ne_one (hy.symm.trans (ordered b a after equalPrefix.symm x y hx))).elim
  simpa using Fintype.card_le_of_injective outputHead injective

#print axioms card_le_of_uniform_suffix_difference

end PEqualNP.Research.OrderedSuffixDifference
