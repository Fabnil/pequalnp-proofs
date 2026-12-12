import Mathlib

namespace CensusLightSide

def slice {p : ℕ} (S : Finset (Fin p → Bool)) (i : Fin p) (b : Bool) :
    Finset (Fin p → Bool) :=
  S.filter fun y => y i = b

theorem slice_card_add {p : ℕ} (S : Finset (Fin p → Bool)) (i : Fin p) :
    (slice S i false).card + (slice S i true).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_union, slice, Finset.mem_filter, ← and_or_left]
    cases y i <;> simp
  · rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [slice, Finset.mem_filter] at h0 h1
    rw [h0.2] at h1
    exact Bool.noConfusion h1.2

theorem disjoint_heavy {p k : ℕ} (S : Finset (Fin p → Bool)) (hS : S.card ≤ k)
    (i : Fin p) :
    ¬ (k / 2 < (slice S i false).card ∧ k / 2 < (slice S i true).card) := by
  rintro ⟨h0, h1⟩
  have hsum := slice_card_add S i
  omega

theorem light_slices_and_exception {p k : ℕ} (S : Finset (Fin p → Bool))
    (s : Fin p → Bool)
    (hs : ∀ (i : Fin p) (b : Bool), k / 2 < (slice S i b).card → s i ≠ b) :
    (∀ i, (slice S i (s i)).card ≤ k / 2) ∧
      (∀ y, y ∈ S ↔ (∃ i, y ∈ slice S i (s i)) ∨
        (y = fun i => !(s i)) ∧ y ∈ S) := by
  constructor
  · intro i
    exact le_of_not_gt (fun h => hs i (s i) h rfl)
  · intro y
    constructor
    · intro hy
      by_cases hit : ∃ i, y ∈ slice S i (s i)
      · exact Or.inl hit
      · apply Or.inr
        refine ⟨funext (fun i => ?_), hy⟩
        have hne : y i ≠ s i := fun h => hit ⟨i, Finset.mem_filter.mpr ⟨hy, h⟩⟩
        cases hyi : y i <;> cases hsi : s i <;> simp_all
    · rintro (⟨i, hi⟩ | ⟨_, hy⟩)
      · exact (Finset.mem_filter.mp hi).1
      · exact hy

theorem selection_step {p k : ℕ} (S : Finset (Fin p → Bool))
    (s : Fin p → Bool)
    (hs : ∀ (i : Fin p) (b : Bool), k / 2 < (slice S i b).card → s i ≠ b)
    (chosen : Fin p → Option (Fin p → Bool))
    (valid : ∀ i y, chosen i = some y → y ∈ slice S i (s i))
    (complete : ∀ i, (slice S i (s i)).Nonempty → (chosen i).isSome) :
    (∀ i, (slice S i (s i)).card ≤ k / 2) ∧
      ((∃ i y, chosen i = some y) ∨ (fun i => !(s i)) ∈ S ↔ S.Nonempty) := by
  obtain ⟨bound, cover⟩ := light_slices_and_exception S s hs
  refine ⟨bound, ?_⟩
  constructor
  · rintro (⟨i, y, h⟩ | h)
    · exact ⟨y, (Finset.mem_filter.mp (valid i y h)).1⟩
    · exact ⟨_, h⟩
  · rintro ⟨y, hy⟩
    rcases (cover y).mp hy with ⟨i, hi⟩ | ⟨rfl, hy⟩
    · have h := complete i ⟨y, hi⟩
      cases e : chosen i with
      | none => simp [e] at h
      | some w => exact Or.inl ⟨i, w, e⟩
    · exact Or.inr hy

theorem census_halving {p k : ℕ} (S : Finset (Fin p → Bool)) (bound : S.card ≤ k) :
    let slice := fun (i : Fin p) (b : Bool) => S.filter (fun y => y i = b)
    (∀ i, ¬ (k / 2 < (slice i false).card ∧ k / 2 < (slice i true).card)) ∧
    ∀ s : Fin p → Bool,
      (∀ i b, k / 2 < (slice i b).card → s i ≠ b) →
      (∀ i, (slice i (s i)).card ≤ k / 2) ∧
      (∀ y, y ∈ S ↔ (∃ i, y ∈ slice i (s i)) ∨ (y = fun i => !(s i)) ∧ y ∈ S) := by
  exact ⟨disjoint_heavy S bound, light_slices_and_exception S⟩

theorem maximum_census_unique {α : Type*} (S T : Finset α) {k : ℕ}
    (bound : S.card ≤ k) (inside : T ⊆ S) (count : T.card = k) : T = S :=
  Finset.eq_of_subset_of_card_le inside (count ▸ bound)

end CensusLightSide
