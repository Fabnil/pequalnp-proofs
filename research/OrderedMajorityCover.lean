import Mathlib.Data.Finset.Card

namespace PEqualNP.Research.OrderedMajorityCover

variable {Cell : Type*} [DecidableEq Cell]

def majority (A B C : Finset Cell) : Finset Cell :=
  (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)

theorem exists_cover_of_pairs (models : Finset (Finset Cell)) (nonempty : models.Nonempty)
    (closed : ∀ A ∈ models, ∀ B ∈ models, ∀ C ∈ models, majority A B C ∈ models)
    (S : Finset Cell)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ∃ model ∈ models, a ∈ model ∧ b ∈ model) :
    ∃ model ∈ models, S ⊆ model := by
  by_cases small : S.card ≤ 2
  · rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with zero | one | two
    · obtain ⟨model, hmodel⟩ := nonempty
      exact ⟨model, hmodel, Finset.card_eq_zero.mp zero ▸ Finset.empty_subset _⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
      subst S
      obtain ⟨model, hmodel, ha, _⟩ := pairs a (by simp) a (by simp)
      exact ⟨model, hmodel, Finset.singleton_subset_iff.mpr ha⟩
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp two
      subst S
      obtain ⟨model, hmodel, ha, hb⟩ := pairs a (by simp) b (by simp)
      exact ⟨model, hmodel, Finset.insert_subset_iff.mpr
        ⟨ha, Finset.singleton_subset_iff.mpr hb⟩⟩
  · obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ S := hTS (by simp [hT])
    have hb : b ∈ S := hTS (by simp [hT])
    have hc : c ∈ S := hTS (by simp [hT])
    have restricted (j : Cell) :
        ∀ x ∈ S.erase j, ∀ y ∈ S.erase j, ∃ model ∈ models, x ∈ model ∧ y ∈ model :=
      fun x hx y hy => pairs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    obtain ⟨A, hA, coverA⟩ := exists_cover_of_pairs models nonempty closed
      (S.erase a) (restricted a)
    obtain ⟨B, hB, coverB⟩ := exists_cover_of_pairs models nonempty closed
      (S.erase b) (restricted b)
    obtain ⟨C, hC, coverC⟩ := exists_cover_of_pairs models nonempty closed
      (S.erase c) (restricted c)
    refine ⟨majority A B C, closed A hA B hB C hC, ?_⟩
    intro x hx
    simp only [majority, Finset.mem_union, Finset.mem_inter]
    have keep {y : Cell} (hne : x ≠ y) : x ∈ S.erase y :=
      Finset.mem_erase.mpr ⟨hne, hx⟩
    by_cases hxa : x = a
    · subst x
      exact Or.inr ⟨coverB (keep hab), coverC (keep hac)⟩
    · by_cases hxb : x = b
      · subst x
        exact Or.inl (Or.inr ⟨coverA (keep hab.symm), coverC (keep hbc)⟩)
      · exact Or.inl (Or.inl ⟨coverA (keep hxa), coverB (keep hxb)⟩)
termination_by S.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem (by assumption)

theorem exists_missing_pair (models : Finset (Finset Cell)) (nonempty : models.Nonempty)
    (closed : ∀ A ∈ models, ∀ B ∈ models, ∀ C ∈ models, majority A B C ∈ models)
    (S : Finset Cell) (no_cover : ∀ model ∈ models, ¬ S ⊆ model) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ model ∈ models, ¬ (a ∈ model ∧ b ∈ model) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨model, hmodel, covers⟩ := exists_cover_of_pairs models nonempty closed S h
  exact no_cover model hmodel covers

end PEqualNP.Research.OrderedMajorityCover

#print axioms PEqualNP.Research.OrderedMajorityCover.exists_cover_of_pairs
#print axioms PEqualNP.Research.OrderedMajorityCover.exists_missing_pair
