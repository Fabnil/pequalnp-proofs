import Mathlib

namespace PEqualNP.Research.OrderedSweepGuards

/-- Rounding the disjoint pairs with even lower endpoints. -/
def evenRound (up : Bool) (x : ℕ) : ℕ :=
  2 * (x / 2) + (if up then 1 else 0)

/-- Rounding the disjoint pairs with odd lower endpoints leaves zero fixed. -/
def oddRound (up : Bool) (x : ℕ) : ℕ :=
  if x = 0 then 0 else 1 + evenRound up (x - 1)

/-- Collapse one edge whose lower endpoint has scratch bit one. -/
def centerCollapse (up : Bool) (c x : ℕ) : ℕ :=
  if up then
    if x = 2 * c + 1 then x + 1 else x
  else
    if x = 2 * c + 2 then x - 1 else x

/-- A matched scratch enables a global unit move. A mismatch keeps the work
index during emission. Cleanup restores scratch zero in both cases. -/
theorem guardedShift (j : ℕ) (hj : 0 < j) (up ok : Bool) :
    evenRound false (oddRound up (evenRound (if ok then up else !up) (2 * j))) =
      2 * (if ok then if up then j + 1 else j - 1 else j) := by
  cases up <;> cases ok <;> simp [evenRound, oddRound, show 2 * j ≠ 0 by omega] <;> omega

/-- A matched scratch enables only the directed move at the chosen central
edge. The opposite endpoints are untouched, including with a failed guard. -/
theorem guardedCenter (j c : ℕ) (up ok : Bool) :
    evenRound false
        (centerCollapse up c (evenRound (if ok then up else !up) (2 * j))) =
      2 * (if ok then
        if up then (if j = c then j + 1 else j)
        else (if j = c + 1 then j - 1 else j)
      else j) := by
  cases up <;> cases ok <;> simp [evenRound, centerCollapse] <;>
    split_ifs <;> omega

/-- Counting up to the target offset and then counting back transports one
central edge to the desired elementary edge without moving other states. -/
theorem translatedCenter (j e c : ℕ) (he : e ≤ c) (up ok : Bool) :
    let offset := c - e
    let moved := if ok then
      if up then (if j + offset = c then j + offset + 1 else j + offset)
      else (if j + offset = c + 1 then j + offset - 1 else j + offset)
    else j + offset
    moved - offset =
      (if ok then
        if up then (if j = e then j + 1 else j)
        else (if j = e + 1 then j - 1 else j)
      else j) := by
  cases up <;> cases ok <;> dsimp <;> (try split_ifs) <;> omega

end PEqualNP.Research.OrderedSweepGuards
