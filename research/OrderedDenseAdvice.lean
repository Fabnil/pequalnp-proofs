import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.ResolutionCover.OrderedDenseAdvice

/-- A rank-four nondecreasing map has one missing image point and one
adjacent repeated input pair. -/
def insertOrdinal (missing : Fin 5) (i : Nat) : Nat :=
  if i < missing.val then i else i + 1

def mergeOrdinal (duplicate : Fin 4) (i : Nat) : Nat :=
  if i ≤ duplicate.val then i else i - 1

def physicalTable (missing : Fin 5) (duplicate : Fin 4) : List Nat :=
  List.ofFn fun i : Fin 5 => insertOrdinal missing (mergeOrdinal duplicate i.val)

def relativeTable (previousMissing : Fin 5) (currentDuplicate : Fin 4) : List Nat :=
  List.ofFn fun i : Fin 4 => mergeOrdinal currentDuplicate (insertOrdinal previousMissing i.val)

def relativeTypes (ma mb : Fin 5) (da db : Fin 4) : List (List Nat) :=
  [relativeTable ma da, relativeTable ma db, relativeTable mb da, relativeTable mb db]

def identityTable : List Nat := [0, 1, 2, 3]

def relativeDown (topFixed : Bool) : List Nat :=
  if topFixed then [0, 0, 1, 3] else [0, 0, 1, 2]

def relativeUp : List Nat := [1, 2, 3, 3]

def sameDown (topFixed : Bool) : List Nat :=
  if topFixed then [0, 0, 1, 2, 4] else [0, 0, 1, 2, 3]

def sameUp : List Nat := [1, 2, 3, 4, 4]

def switchDown (topFixed : Bool) : List Nat :=
  if topFixed then [0, 1, 2, 4, 4] else [0, 1, 2, 3, 3]

def switchUp : List Nat := [1, 1, 2, 3, 4]

def Exceptional (types : List (List Nat)) (topFixed : Bool) : Prop :=
  types.count identityTable = 2 ∧ relativeDown topFixed ∈ types ∧ relativeUp ∈ types

def SameType (p q : List Nat) (types : List (List Nat)) (topFixed : Bool) : Prop :=
  p = sameDown topFixed ∧ q = sameUp ∧
    types = [relativeDown topFixed, identityTable, identityTable, relativeUp]

def SwitchType (p q : List Nat) (types : List (List Nat)) (topFixed : Bool) : Prop :=
  p = switchDown topFixed ∧ q = switchUp ∧
    types = [identityTable, relativeDown topFixed, relativeUp, identityTable]

/-- Exhaustion of the two exceptional ordinal alphabets, including both named
orders of the physical letters. The four relative types are aa, ab, ba, bb. -/
theorem exceptional_embeddings :
    ∀ (ma mb : Fin 5) (da db : Fin 4) (topFixed : Bool),
      Exceptional (relativeTypes ma mb da db) topFixed →
      let p := physicalTable ma da
      let q := physicalTable mb db
      SameType p q (relativeTypes ma mb da db) topFixed ∨
        SameType q p (relativeTypes mb ma db da) topFixed ∨
        SwitchType p q (relativeTypes ma mb da db) topFixed ∨
        SwitchType q p (relativeTypes mb ma db da) topFixed := by
  unfold Exceptional SameType SwitchType
  decide

namespace OppositeShifts

abbrev State := Fin 5

def lower : State → State := ![0, 0, 1, 2, 3]
def raise : State → State := ![1, 2, 3, 4, 4]

def step (letter : Bool) : State → State := if letter then raise else lower

def run (word : List Bool) (initial : State) : State :=
  word.foldl (fun state letter => step letter state) initial

theorem run_append (left right : List Bool) (q : State) :
    run (left ++ right) q = run right (run left q) := by
  simp only [run, List.foldl_append]

def cell (marked : Bool) : List Bool := if marked then [true, true] else [false, true]

def scan (marks : List Bool) : List Bool := marks.flatMap cell

def row (marks : List Bool) : List Bool := [false, false] ++ scan marks

private theorem unmarked_fixes :
    ∀ q : State, 1 ≤ q → run (cell false) q = q := by decide

private theorem unmarked_small :
    ∀ q : State, q ≤ 1 → run (cell false) q ≤ 1 := by decide

private theorem unmarked_low :
    ∀ q : State, q < 4 → run (cell false) q < 4 := by decide

private theorem marked_small :
    ∀ q : State, q ≤ 1 → run (cell true) q < 4 := by decide

private theorem entry_small :
    ∀ q : State, q < 4 → run [false, false] q ≤ 1 := by decide

private theorem no_mark_preserves_low (marks : List Bool) (absent : marks.count true = 0)
    {q : State} (low : q < 4) : run (scan marks) q < 4 := by
  induction marks generalizing q with
  | nil => exact low
  | cons marked tail ih =>
    change run (cell marked ++ scan tail) q < 4
    rw [run_append]
    cases marked
    · simp at absent
      exact ih absent (unmarked_low q low)
    · simp at absent

private theorem one_mark_preserves_low (marks : List Bool) (single : marks.count true ≤ 1)
    {q : State} (small : q ≤ 1) : run (scan marks) q < 4 := by
  induction marks generalizing q with
  | nil => exact Nat.lt_of_le_of_lt small (by decide)
  | cons marked tail ih =>
    change run (cell marked ++ scan tail) q < 4
    rw [run_append]
    cases marked
    · simp at single
      exact ih single (unmarked_small q small)
    · simp at single
      exact no_mark_preserves_low tail single (marked_small q small)

theorem row_preserves_low (marks : List Bool) (single : marks.count true ≤ 1)
    {q : State} (low : q < 4) : run (row marks) q < 4 := by
  rw [row, run_append]
  exact one_mark_preserves_low marks single (entry_small q low)

private def topTrack (found : Bool) : State := if found then 4 else 2

private theorem cell_topTrack : ∀ (marked found : Bool),
    run (cell marked) (topTrack found) = topTrack (found || marked) := by decide

private theorem scan_topTrack (marks : List Bool) (found : Bool) :
    run (scan marks) (topTrack found) = topTrack (found || marks.any id) := by
  induction marks generalizing found with
  | nil => cases found <;> rfl
  | cons marked tail ih =>
    change run (cell marked ++ scan tail) (topTrack found) =
      topTrack (found || (marked || tail.any id))
    rw [run_append, cell_topTrack, ih, Bool.or_assoc]

theorem row_from_top (marks : List Bool) :
    run (row marks) 4 = if marks.any id then 4 else 2 := by
  rw [row, run_append]
  change run (scan marks) (topTrack false) = _
  exact scan_topTrack marks false

def rowsWord (rows : List (List Bool)) : List Bool := rows.flatMap row

theorem all_marked_preserve_top (rows : List (List Bool))
    (marked : rows.all (fun row => row.any id) = true) :
    run (rowsWord rows) 4 = 4 := by
  induction rows with
  | nil => rfl
  | cons marks rest ih =>
    have parts : marks.any id = true ∧ rest.all (fun row => row.any id) = true := by
      simpa [List.all_cons, Bool.and_eq_true] using marked
    change run (row marks ++ rowsWord rest) 4 = 4
    rw [run_append, row_from_top, parts.1]
    exact ih parts.2

theorem rows_preserve_low (rows : List (List Bool))
    (single : ∀ marks ∈ rows, marks.count true ≤ 1) {q : State} (low : q < 4) :
    run (rowsWord rows) q < 4 := by
  induction rows generalizing q with
  | nil => exact low
  | cons marks rest ih =>
    change run (row marks ++ rowsWord rest) q < 4
    rw [run_append]
    exact ih (fun r hr => single r (List.mem_cons_of_mem _ hr))
      (row_preserves_low marks (single marks (by simp)) low)

theorem empty_row_lowers_top (rows : List (List Bool))
    (single : ∀ marks ∈ rows, marks.count true ≤ 1)
    (empty : rows.all (fun row => row.any id) = false) :
    run (rowsWord rows) 4 < 4 := by
  induction rows with
  | nil => cases empty
  | cons marks rest ih =>
    have restSingle : ∀ r ∈ rest, r.count true ≤ 1 :=
      fun r hr => single r (List.mem_cons_of_mem _ hr)
    change run (row marks ++ rowsWord rest) 4 < 4
    rw [run_append, row_from_top]
    cases marked : marks.any id
    · exact rows_preserve_low rest restSingle (by decide)
    · have restEmpty : rest.all (fun row => row.any id) = false := by
        simpa [List.all_cons, marked] using empty
      exact ih restSingle restEmpty

def lead (left : List (List Bool)) : List Bool := [true, true, true, true] ++ rowsWord left

/-- In a safe word with an empty row in exactly one half, the two paths
force the state-four probe to report whether the empty row is on the right. -/
theorem forced_probe_paths (left right : List (List Bool))
    (leftSingle : ∀ marks ∈ left, marks.count true ≤ 1)
    (rightSingle : ∀ marks ∈ right, marks.count true ≤ 1)
    (side : left.all (fun row => row.any id) = !(right.all fun row => row.any id)) :
    run (lead left ++ rowsWord right) 0 < 4 ∧
      (right.all (fun row => row.any id) = false → run (lead left) 0 = 4) ∧
      (right.all (fun row => row.any id) = true → run (rowsWord right) 4 = 4) := by
  constructor
  · rw [run_append, lead, run_append]
    change run (rowsWord right) (run (rowsWord left) 4) < 4
    cases rightMarked : right.all (fun row => row.any id)
    · have leftMarked : left.all (fun row => row.any id) = true := by
        simpa [rightMarked] using side
      rw [all_marked_preserve_top left leftMarked]
      exact empty_row_lowers_top right rightSingle rightMarked
    · have leftEmpty : left.all (fun row => row.any id) = false := by
        simpa [rightMarked] using side
      exact rows_preserve_low right rightSingle (empty_row_lowers_top left leftSingle leftEmpty)
  · refine ⟨?_, all_marked_preserve_top right⟩
    intro rightEmpty
    have leftMarked : left.all (fun row => row.any id) = true := by
      simpa [rightEmpty] using side
    rw [lead, run_append]
    exact all_marked_preserve_top left leftMarked

end OppositeShifts

end PEqualNP.ResolutionCover.OrderedDenseAdvice
