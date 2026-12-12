import Mathlib

namespace PEqualNP.Research.LaneRankSum

open Finset

theorem card_lane_image {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β → β) :
    (univ.image (fun s : α × β => (s.1, f s.1 s.2))).card =
      ∑ a, (univ.image (f a)).card := by
  let emb (a : α) : β ↪ α × β := ⟨fun b => (a, b), by
    intro b₁ b₂ h
    exact congrArg Prod.snd h⟩
  let lane (a : α) : Finset (α × β) := (univ.image (f a)).map (emb a)
  have hImage :
      univ.image (fun s : α × β => (s.1, f s.1 s.2)) = univ.biUnion lane := by
    ext z
    constructor
    · rintro hz
      obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨a, mem_univ a,
        mem_map.mpr ⟨f a b, mem_image_of_mem (f a) (mem_univ b), rfl⟩⟩
    · rintro hz
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem _ (mem_univ (a, b))
  have hDisjoint : (Set.univ : Set α).PairwiseDisjoint lane := by
    intro a _ a' _ hne
    refine disjoint_left.mpr (fun z hz hz' => hne ?_)
    obtain ⟨_, _, hza⟩ := mem_map.mp hz
    obtain ⟨_, _, hza'⟩ := mem_map.mp hz'
    exact congrArg Prod.fst (hza.trans hza'.symm)
  rw [hImage, card_biUnion (by simpa using hDisjoint)]
  simp [lane]

theorem card_binary_lane_image {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β → β)
    (accept : α → Prop) [DecidablePred accept]
    (hRank : ∀ a, (univ.image (f a)).card = if accept a then 2 else 1) :
    (univ.image (fun s : α × β => (s.1, f s.1 s.2))).card =
      Fintype.card α + (univ.filter accept).card := by
  rw [card_lane_image]
  have hAdd (a : α) :
      (univ.image (f a)).card = 1 + if accept a then 1 else 0 := by
    rw [hRank]
    split <;> simp_all
  simp_rw [hAdd]
  rw [sum_add_distrib]
  simp

#print axioms card_lane_image
#print axioms card_binary_lane_image

end PEqualNP.Research.LaneRankSum
