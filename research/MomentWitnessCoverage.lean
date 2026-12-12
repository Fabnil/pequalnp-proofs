import Mathlib

open Finset

namespace MomentWitnessCoverage

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]

def slice (a : ι → G) (s : Finset ι) : G :=
  ∑ i ∈ s, a i

/-- A selector chooses the first option on s and the second elsewhere.
This predicate requires every equal-profile subboard to cover every fibre. -/
def forcesCoverage (a b : ι → G) (s : Finset ι) : Prop :=
  ∀ u v : Finset ι, slice a u + slice b v = slice a s + slice b sᶜ →
    ∀ i, i ∈ u ∨ i ∈ v

theorem subset_of_equal_slice {a b : ι → G} {s u : Finset ι}
    (hs : forcesCoverage a b s) (h : slice a u = slice a s) : s ⊆ u := by
  intro i hi
  have hc := hs u sᶜ (by rw [h]) i
  exact hc.resolve_right (fun hi' ↦ (mem_compl.mp hi') hi)

/-- Coverage certificates inject into the first-slice profiles, even if
their complete profiles were chosen separately for different selectors. -/
theorem slice_injective_on (a b : ι → G) :
    Set.InjOn (slice a) {s | forcesCoverage a b s} := by
  intro s hs t ht h
  exact Subset.antisymm (subset_of_equal_slice hs h.symm) (subset_of_equal_slice ht h)

noncomputable def safeMasks (a b : ι → G) : Finset (Finset ι) := by
  classical
  exact univ.filter (forcesCoverage a b)

theorem card_safeMasks (a b : ι → G) [DecidableEq G] :
    (safeMasks a b).card ≤ (univ.image (slice a)).card := by
  classical
  have hi : Set.InjOn (slice a) (safeMasks a b : Set (Finset ι)) := by
    intro s hs t ht he
    exact slice_injective_on a b (mem_filter.mp hs).2 (mem_filter.mp ht).2 he
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_subset_image (subset_univ _))

theorem card_safeMasks_le_universe (a b : ι → G) [Fintype G] :
    (safeMasks a b).card ≤ Fintype.card G := by
  classical
  exact (card_safeMasks a b).trans (card_le_univ _)

theorem all_forcing_implies_subset_sum_injective (a b : ι → G)
    (h : ∀ s, forcesCoverage a b s) :
    Function.Injective (slice a) :=
  fun s t he ↦ slice_injective_on a b (h s) (h t) he

theorem identical_slices_iff [IsLeftCancelAdd G] (a : ι → G) :
    (∀ s, forcesCoverage a a s) ↔ Function.Injective (slice a) := by
  refine ⟨all_forcing_implies_subset_sum_injective a a, ?_⟩
  intro hinj s u v h i
  have hsum (t : Finset ι) : slice a t + slice a tᶜ = slice a univ := by
    exact sum_add_sum_compl t a
  have hsplit : slice a (u ∪ v) + slice a (u ∩ v) = slice a u + slice a v := by
    exact sum_union_inter
  have he : slice a (u ∩ v) = slice a (u ∪ v)ᶜ := by
    apply add_left_cancel (a := slice a (u ∪ v))
    rw [hsplit, h, hsum s, hsum (u ∪ v)]
  by_contra! hi
  have hm : i ∈ (u ∪ v)ᶜ := mem_compl.mpr (by simp [hi.1, hi.2])
  rw [← hinj he] at hm
  exact hi.1 (mem_inter.mp hm).1

end MomentWitnessCoverage
