import OrderedSmallGenerators

namespace PEqualNP.ResolutionCover.OrderedUnanchoredReplay

open OrderedSmallGenerators (State Map run run_append enabled run_enabled)

def a (q : State) : State := if q = 3 then 2 else 0
def b (q : State) : State := if q ≤ 1 then q + 1 else 3

def writeHigh (flags : List Bool) : List Map :=
  [b] ++ enabled [b, a] flags ++ [b, b, a]

def writeLow (flags : List Bool) : List Map :=
  enabled [b, a, b] flags ++ [a]

def encoding (value : Bool) : State := if value then 2 else 0

theorem writeHigh_effect (flags : List Bool) (value : Bool) :
    run (writeHigh flags) (encoding value) =
      encoding (value || !(flags.any id)) := by
  rw [writeHigh, run_append, run_append, run_enabled _ (by decide)]
  cases flags.any id <;> cases value <;> rfl

theorem writeLow_effect (flags : List Bool) (value : Bool) :
    run (writeLow flags) (encoding value) = encoding (value && flags.any id) := by
  rw [writeLow, run_append, run_enabled _ (by decide)]
  cases flags.any id <;> cases value <;> rfl

def someClear (rows : List (List Bool)) : Bool :=
  rows.any fun flags => !(flags.any id)

private theorem forward (rows : List (List Bool)) (value : Bool) :
    run (rows.flatMap writeHigh) (encoding value) = encoding (value || someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons flags tail ih =>
    rw [List.flatMap_cons, run_append, writeHigh_effect, ih]
    simp only [someClear, List.any_cons, Bool.or_assoc]

private theorem reverse (rows : List (List Bool)) (value : Bool) :
    run (rows.flatMap writeLow) (encoding value) = encoding (value && !someClear rows) := by
  induction rows generalizing value with
  | nil => cases value <;> rfl
  | cons flags tail ih =>
    rw [List.flatMap_cons, run_append, writeLow_effect, ih]
    simp only [someClear, List.any_cons]
    cases flags.any id <;> cases tail.any (fun flags => !(flags.any id)) <;> cases value <;> rfl

/-- The queried state is 2. The actual start always finishes at 1.
For a negative input the path from the probe ends at the forbidden 3. -/
theorem single_block_probe_paths (rows : List (List Bool)) :
    let first := rows.flatMap writeHigh
    let last := rows.flatMap writeLow ++ [b]
    run first 0 = encoding (someClear rows) ∧
      run (first ++ last) 0 = 1 ∧
      (someClear rows = false → run last 2 = 3) := by
  have pre : run (rows.flatMap writeHigh) 0 = encoding (someClear rows) := forward rows false
  refine ⟨pre, ?_, ?_⟩
  · change run (rows.flatMap writeHigh ++ (rows.flatMap writeLow ++ [b])) 0 = 1
    rw [run_append, pre, run_append, reverse]
    cases someClear rows <;> rfl
  · intro none
    change run (rows.flatMap writeLow ++ [b]) (encoding true) = 3
    rw [run_append, reverse, none]
    rfl

end PEqualNP.ResolutionCover.OrderedUnanchoredReplay
