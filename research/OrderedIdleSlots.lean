import Std

namespace PEqualNP.ResolutionCover.OrderedIdleSlots

/-- Interpreting unused clock slots as identities leaves the product unchanged
when the unused slots are removed. -/
theorem idle_slots_preserve_run {α : Type} (slots : List (Option (α → α))) (state : α) :
    (slots.map fun slot => slot.getD id).foldl (fun q update => update q) state =
      (slots.filterMap id).foldl (fun q update => update q) state := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | none => simpa using ih state
    | some update => simpa using ih (update state)

end PEqualNP.ResolutionCover.OrderedIdleSlots
