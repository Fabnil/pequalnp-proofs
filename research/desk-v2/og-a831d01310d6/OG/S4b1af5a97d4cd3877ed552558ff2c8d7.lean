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


end CensusLightSide

theorem OG.S4b1af5a97d4cd3877ed552558ff2c8d7 :
    ∀ (m c : ℕ) (W : Finset (Fin m → Bool)), W.card ≤ c →
      let part := fun (j : Fin m) (v : Bool) => W.filter (fun w => w j = v)
      (∀ j, ¬ (c / 2 < (part j true).card ∧ c / 2 < (part j false).card)) ∧
      ∀ g : Fin m → Bool,
        (∀ j v, c / 2 < (part j v).card → g j ≠ v) →
        (∀ j, (part j (g j)).card ≤ c / 2) ∧
        (∀ w, w ∈ W ↔ (w ∈ W ∧ w = fun j => !(g j)) ∨ (∃ j, w ∈ part j (g j))) := by
  intro m c W hW
  dsimp only
  refine ⟨fun j h => CensusLightSide.disjoint_heavy W hW j ⟨h.2, h.1⟩, ?_⟩
  intro g hg
  obtain ⟨bound, cover⟩ := CensusLightSide.light_slices_and_exception W g hg
  refine ⟨bound, fun w => (cover w).trans ?_⟩
  tauto
