import OrderedUnanchoredReplay

namespace PEqualNP.ResolutionCover.OrderedThresholdPacking

open OrderedSmallGenerators (State Map run run_append)
open OrderedUnanchoredReplay (a b writeHigh writeLow encoding someClear)

abbrev Rows := List (List Bool)

def front (rows : Rows) : List Map := rows.flatMap writeHigh ++ [b]

def back (rows : Rows) : List Map := [a] ++ rows.flatMap writeLow

def blocks (groups : List Rows) : List Map :=
  groups.flatMap fun rows => front rows ++ back rows

private theorem run_front_rows (rows : Rows) (value : Bool) :
    run (rows.flatMap writeHigh) (encoding value) = encoding (value || someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, run_append, OrderedUnanchoredReplay.writeHigh_effect, ih]
    simp only [someClear, List.any_cons, Bool.or_assoc]

private theorem run_back_rows (rows : Rows) (value : Bool) :
    run (rows.flatMap writeLow) (encoding value) = encoding (value && !someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, run_append, OrderedUnanchoredReplay.writeLow_effect, ih]
    simp only [someClear, List.any_cons]
    cases row.any id <;> cases rest.any (fun flags => !(flags.any id)) <;> cases value <;> rfl

private theorem bridge (value : Bool) : a (b (encoding value)) = encoding value := by
  cases value <;> rfl

private theorem run_front (rows : Rows) (value : Bool) :
    run (front rows) (encoding value) = b (encoding (value || someClear rows)) := by
  rw [front, run_append, run_front_rows]
  rfl

private theorem run_back (rows : Rows) (value : Bool) :
    run (back rows) (b (encoding value)) = encoding (value && !someClear rows) := by
  rw [back, run_append]
  change run (rows.flatMap writeLow) (a (b (encoding value))) = _
  rw [bridge, run_back_rows]

theorem block_effect (rows : Rows) (value : Bool) :
    run (front rows ++ back rows) (encoding value) = encoding (value && !someClear rows) := by
  rw [run_append, run_front, run_back]
  cases value <;> cases someClear rows <;> rfl

theorem blocks_zero (groups : List Rows) : run (blocks groups) 0 = 0 := by
  induction groups with
  | nil => rfl
  | cons rows rest ih =>
    change run ((front rows ++ back rows) ++ blocks rest) 0 = 0
    rw [run_append]
    have h := block_effect rows false
    change run (front rows ++ back rows) 0 = encoding (false && !someClear rows) at h
    rw [h]
    exact ih

theorem blocks_two_of_no_clear (groups : List Rows)
    (none : ∀ rows ∈ groups, someClear rows = false) : run (blocks groups) 2 = 2 := by
  induction groups with
  | nil => rfl
  | cons rows rest ih =>
    change run ((front rows ++ back rows) ++ blocks rest) 2 = 2
    rw [run_append]
    have h := block_effect rows true
    change run (front rows ++ back rows) 2 = encoding (true && !someClear rows) at h
    rw [none rows List.mem_cons_self] at h
    rw [h]
    exact ih fun other member => none other (List.mem_cons_of_mem _ member)

/-- A false block must be followed by false blocks. The probe is between
the two bridge letters, and its state is the forbidden terminal state. -/
theorem packed_probe_paths (earlier : List Rows) (rows : Rows) (later : List Rows)
    (nonincreasing : someClear rows = false → ∀ other ∈ later, someClear other = false) :
    let beforeProbe := blocks earlier ++ front rows
    let afterProbe := back rows ++ (blocks later ++ [b])
    run (beforeProbe ++ afterProbe) 0 = 1 ∧
      (someClear rows = true → run beforeProbe 0 = 3) ∧
      (someClear rows = false → run afterProbe 3 = 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [run_append, blocks_zero]
    have h := block_effect rows false
    change run (front rows ++ back rows) 0 = 0 at h
    rw [run_append] at h
    rw [h, blocks_zero]
    rfl
  · intro yes
    rw [run_append, blocks_zero]
    change run (front rows) (encoding false) = 3
    rw [run_front, yes]
    rfl
  · intro no
    have h := run_back rows true
    change run (back rows) 3 = encoding (true && !someClear rows) at h
    rw [no] at h
    rw [run_append, h, run_append]
    change run [b] (run (blocks later) 2) = 3
    rw [blocks_two_of_no_clear later (nonincreasing no)]
    rfl

end PEqualNP.ResolutionCover.OrderedThresholdPacking
