import Mathlib

namespace OG

theorem Sa2f4434049aba1c3cd64b722ee204c79 :
    ∀ (P L : List Bool → Prop) (f : List Bool → List Bool) (a : List Bool)
      (S : Finset (List Bool)) (b : ℕ),
      a ∉ S → b < S.card →
      (∀ x ∈ S, L (f x) ↔ P a ∨ P x) →
      (∀ T : Finset (List Bool), T ⊆ S.image f → (∀ y ∈ T, L y) → T.card ≤ b) →
      ∃ z ∈ insert a S,
        (∃ x ∈ insert a S, P x) ↔ ∃ x ∈ (insert a S).erase z, P x := by
  classical
  intro P L f a S b ha many reduction sparse
  have retain (z : List Bool) (hz : z ∈ insert a S)
      (replace : P z → ∃ y ∈ (insert a S).erase z, P y) :
      ∃ z ∈ insert a S,
        (∃ x ∈ insert a S, P x) ↔ ∃ x ∈ (insert a S).erase z, P x := by
    refine ⟨z, hz, ?_, ?_⟩
    · rintro ⟨x, hx, value⟩
      by_cases ex : x = z
      · exact replace (ex ▸ value)
      · exact ⟨x, Finset.mem_erase.mpr ⟨ex, hx⟩, value⟩
    · rintro ⟨x, hx, value⟩
      exact ⟨x, (Finset.mem_erase.mp hx).2, value⟩
  by_cases inj : Set.InjOn f (S : Set (List Bool))
  · refine retain a (Finset.mem_insert_self a S) ?_
    intro pa
    have allMembers : ∀ y ∈ S.image f, L y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (reduction x hx).2 (Or.inl pa)
    have card : (S.image f).card = S.card := Finset.card_image_iff.mpr inj
    have small := sparse (S.image f) (fun _ h => h) allMembers
    exact (not_lt_of_ge (card ▸ small) many).elim
  · simp only [Set.InjOn, Finset.mem_coe] at inj
    push Not at inj
    obtain ⟨x, hx, y, hy, equalImages, distinct⟩ := inj
    refine retain x (Finset.mem_insert_of_mem hx) ?_
    intro px
    by_cases pa : P a
    · have ax : a ≠ x := fun ex => ha (ex.symm ▸ hx)
      exact ⟨a, Finset.mem_erase.mpr ⟨ax, Finset.mem_insert_self a S⟩, pa⟩
    · have member : L (f y) := equalImages ▸ (reduction x hx).2 (Or.inr px)
      have py : P y := ((reduction y hy).1 member).resolve_left pa
      exact ⟨y, Finset.mem_erase.mpr ⟨distinct.symm, Finset.mem_insert_of_mem hy⟩, py⟩

end OG
