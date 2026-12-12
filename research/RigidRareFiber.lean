import Mathlib

open scoped BigOperators

namespace RigidRareFiber

/-- The symmetric pair, triple, and cubic score equalities
force either the zero trade or exactly three plus four-sets. -/
theorem count_cases (p4 c0 c2 c3 c5 : ℕ)
    (hc0 : c0 ≤ 1)
    (hs : 12 * c0 = 2 * c2 + 8 * c5)
    (hp : 6 * p4 = c2 + 3 * c3 + 10 * c5)
    (ht : 4 * p4 = c3 + 10 * c5) :
    (p4 = 0 ∧ c0 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c5 = 0) ∨
      (p4 = 3 ∧ c0 = 1 ∧ c2 = 2 ∧ c3 = 2 ∧ c5 = 1) := by
  have h5 : c5 = 0 ∨ c5 = 1 := by omega
  rcases h5 with rfl | rfl <;> omega

/-- A pair outside the lone minus five-set lies in no changed four-set. -/
theorem exterior_pair (p4 c2 c3 : ℕ)
    (hp : p4 = c2 + c3) (ht : 2 * p4 = c3) : p4 = 0 := by
  omega

/-- Three of the four-subsets of a five-set leave a triple uncovered. -/
theorem four_subsets_cover {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 5) (P : Finset (Finset α))
    (hP : P ⊆ Q.powersetCard 4) (hcard : P.card ≤ 3) :
    ∃ T ∈ Q.powersetCard 3, ∀ S ∈ P, ¬T ⊆ S := by
  classical
  have hAll : (Q.powersetCard 4).card = 5 := by
    rw [Finset.card_powersetCard, hQ]
    decide
  have hMissing : 1 < (Q.powersetCard 4 \ P).card := by
    rw [Finset.card_sdiff_of_subset hP, hAll]
    omega
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hMissing
  obtain ⟨hA', hAn⟩ := Finset.mem_sdiff.mp hA
  obtain ⟨hB', hBn⟩ := Finset.mem_sdiff.mp hB
  obtain ⟨hAQ, ha⟩ := Finset.mem_powersetCard.mp hA'
  obtain ⟨hBQ, hb⟩ := Finset.mem_powersetCard.mp hB'
  have hunion : A ∪ B = Q := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hAQ hBQ)
    rw [hQ]
    by_contra! hu
    have hAu : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hBu : B = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hAB (hAu.trans hBu.symm)
  let T := A ∩ B
  have hTCard : T.card = 3 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hunion, hQ, ha, hb] at h
    change (A ∩ B).card = 3
    omega
  have hTQ : T ⊆ Q := Finset.inter_subset_left.trans hAQ
  let covering := (Q.powersetCard 4).filter (T ⊆ ·)
  have hCovering : covering.card = 2 := by
    change ((Q.powersetCard 4).filter (T ⊆ ·)).card = 2
    rw [Finset.card_filter_powersetCard_subset T Q 4 hTQ (by omega), hQ, hTCard]
    decide
  have hABCover : {A, B} ⊆ covering := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA', Finset.inter_subset_left⟩
    · exact Finset.mem_filter.mpr ⟨hB', Finset.inter_subset_right⟩
  have hExact : {A, B} = covering := Finset.eq_of_subset_of_card_le hABCover (by
    rw [hCovering]
    simp [hAB])
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTQ, hTCard⟩, ?_⟩
  intro S hS hTS
  have hSC : S ∈ covering := Finset.mem_filter.mpr ⟨hP hS, hTS⟩
  rw [← hExact] at hSC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hSC
  rcases hSC with rfl | rfl
  · exact hAn hS
  · exact hBn hS

end RigidRareFiber
