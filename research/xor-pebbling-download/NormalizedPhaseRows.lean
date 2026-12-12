import Mathlib

namespace NormalizedPhaseRows

/-- The X coordinates of a word are L, b, and c, from low to high bit.
    The Y coordinate at the low bit is the unique trigger for the L pin.
    The other three pin supports are masks of Y coordinates. -/
def branch (twoClauses : Bool) (negL bPins cPins y : Nat) : Nat :=
  (List.range 8).foldl (fun words x =>
    let l := x.testBit 0
    let b := x.testBit 1
    let c := x.testBit 2
    let allowed :=
      (b || c) && (!twoClauses || b || l) &&
      (y.testBit 0 || l) && ((y &&& negL) == 0 || !l) &&
      ((y &&& bPins) == 0 || b) && ((y &&& cPins) == 0 || c)
    if allowed then words + 2 ^ x else words) 0

def transversal (words : Nat) : Bool :=
  (List.range 4).all fun x => words.testBit x != words.testBit (7 - x)

def halfCube (words : Nat) : Bool :=
  [85, 170, 51, 204, 15, 240].contains words

/-- The possible row kinds when the Y-only clauses can allow either
    representative or both. The two flags record unit and majority rows. -/
def rowKinds (twoClauses : Bool) (negL bPins cPins y : Nat) : Bool × Bool :=
  let first := branch twoClauses negL bPins cPins y
  let second := branch twoClauses negL bPins cPins (7 - y)
  let options := [first, second, first ||| second].filter transversal
  (options.any halfCube, options.any fun words => !halfCube words)

def withRow (flags kinds : Bool × Bool) : Bool × Bool :=
  ((flags.1 && kinds.1) || (flags.2 && kinds.2),
   (flags.2 && kinds.1) || (flags.1 && kinds.2))

def supports (flags : Bool × Bool) (parity : Bool) : Prop :=
  (if parity then flags.2 else flags.1) = true

theorem supportsWithRow {flags kinds : Bool × Bool} {prior row : Bool}
    (hp : supports flags prior) (hr : supports kinds row) :
    supports (withRow flags kinds) (Bool.xor prior row) := by
  cases prior <;> cases row <;> simp_all [supports, withRow]

theorem supportsFold {kinds : List (Bool × Bool)} {selected : List Bool}
    (valid : List.Forall₂ supports kinds selected)
    {flags : Bool × Bool} {prior : Bool} (hp : supports flags prior) :
    supports (kinds.foldl withRow flags) (selected.foldl Bool.xor prior) := by
  induction valid generalizing flags prior with
  | nil => exact hp
  | cons hr _ ih => exact ih (supportsWithRow hp hr)

def rowOptions (twoClauses : Bool) (negL bPins cPins : Nat) : List (Bool × Bool) :=
  (List.range 4).map (rowKinds twoClauses negL bPins cPins)

/-- Track the possible parities for the prefix of rows already chosen. -/
def possibleParities (twoClauses : Bool) (negL bPins cPins : Nat) : Bool × Bool :=
  (rowOptions twoClauses negL bPins cPins).foldl withRow (true, false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- With the normalized nonempty supports, no choice of four transversal rows
    can have an odd number of majority rows. -/
theorem odd_impossible (twoClauses : Bool) (negL bPins cPins : Fin 8)
    (hc : cPins.val ≠ 0) (hb : twoClauses = false → bPins.val ≠ 0) :
    (possibleParities twoClauses negL bPins cPins).2 = false := by
  cases twoClauses <;> revert negL bPins cPins hc hb <;> decide

theorem even_majority_rows (twoClauses : Bool) (negL bPins cPins : Fin 8)
    (hc : cPins.val ≠ 0) (hb : twoClauses = false → bPins.val ≠ 0)
    (selected : List Bool)
    (valid : List.Forall₂ supports (rowOptions twoClauses negL bPins cPins) selected) :
    selected.foldl Bool.xor false = false := by
  have hp : supports (possibleParities twoClauses negL bPins cPins)
      (selected.foldl Bool.xor false) := supportsFold valid rfl
  by_contra h
  have ht : selected.foldl Bool.xor false = true := Bool.eq_true_of_not_eq_false h
  simp [ht, supports, odd_impossible twoClauses negL bPins cPins hc hb] at hp

#print axioms NormalizedPhaseRows.even_majority_rows

end NormalizedPhaseRows
