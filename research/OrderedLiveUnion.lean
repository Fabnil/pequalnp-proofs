import Mathlib.Data.Finset.Union

namespace OrderedLiveUnion

variable {Cell Block : Type*} [DecidableEq Cell]

/-- The coordinatewise union of all finite tables in a family. -/
def greatest (models : Finset (Finset Cell)) : Finset Cell :=
  models.biUnion id

theorem subset_greatest {models : Finset (Finset Cell)} {table : Finset Cell}
    (member : table ∈ models) : table ⊆ greatest models := by
  intro cell marked
  exact Finset.mem_biUnion.mpr ⟨table, member, marked⟩

theorem greatest_mem {models : Finset (Finset Cell)}
    (nonempty : models.Nonempty)
    (closed : ∀ a ∈ models, ∀ b ∈ models, a ∪ b ∈ models) :
    greatest models ∈ models := by
  have collect : ∀ tables : Finset (Finset Cell),
      tables ⊆ models → tables.Nonempty → greatest tables ∈ models := by
    intro tables
    induction tables using Finset.induction_on with
    | empty => simp
    | insert table tables _ ih =>
      intro inside _
      have member : table ∈ models := inside (Finset.mem_insert_self table tables)
      by_cases rest : tables.Nonempty
      · have restInside : tables ⊆ models := fun _ h => inside (Finset.mem_insert_of_mem h)
        simpa only [greatest, Finset.biUnion_insert, id_eq] using
          closed table member (greatest tables) (ih restInside rest)
      · have empty : tables = ∅ := Finset.not_nonempty_iff_eq_empty.mp rest
        simpa [empty, greatest] using member
  exact collect models (fun _ member => member) nonempty

variable [DecidableEq Block]

/-- Blocks with a deleted mark when passing from the upper table to a subtable. -/
def changedBlocks (blockOf : Cell → Block) (upper table : Finset Cell) : Finset Block :=
  (upper \ table).image blockOf

theorem changedBlocks_antitone (blockOf : Cell → Block) (upper : Finset Cell)
    {a b : Finset Cell} (hab : a ⊆ b) :
    changedBlocks blockOf upper b ⊆ changedBlocks blockOf upper a := by
  intro block changed
  obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp changed
  obtain ⟨marked, deleted⟩ := Finset.mem_sdiff.mp hcell
  exact Finset.mem_image.mpr ⟨cell, Finset.mem_sdiff.mpr ⟨marked, fun h => deleted (hab h)⟩, rfl⟩

/-- A subtable may delete marks only in blocks left live by the restriction. -/
theorem live_feasible_iff (blockOf : Cell → Block) (upper : Finset Cell)
    (live : Finset Block) (models : Finset (Finset Cell))
    (below : ∀ table ∈ models, table ⊆ upper)
    (closed : ∀ a ∈ models, ∀ b ∈ models, a ∪ b ∈ models) :
    (∃ table ∈ models, table ⊆ upper ∧ changedBlocks blockOf upper table ⊆ live) ↔
      models.Nonempty ∧ changedBlocks blockOf upper (greatest models) ⊆ live := by
  constructor
  · rintro ⟨table, member, _, respectsLive⟩
    exact ⟨⟨table, member⟩,
      (changedBlocks_antitone blockOf upper (subset_greatest member)).trans respectsLive⟩
  · rintro ⟨nonempty, respectsLive⟩
    have member := greatest_mem nonempty closed
    exact ⟨greatest models, member, below _ member, respectsLive⟩

end OrderedLiveUnion
