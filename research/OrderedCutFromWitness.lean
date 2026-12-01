import OrderedCutBlock

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedCutFromWitness

open OrderedCutBlock

abbrev Label := State → Bool

def low : Label := fun q => !(encode q 1)

def onlyZero : Label := fun q => decide (q = 0)

def Follows (f : Update) (start finish : Label) : Prop :=
  ∀ q, start q ≤ finish (f q)

/-- A cut trace carries the label at each layer and its exact edge conditions. -/
inductive Trace : List Update → Label → Label → Type
  | nil (label : Label) : Trace [] label label
  | cons {acts : List Update} {f : Update} {A B C : Label}
      (step : Follows f A B) (tail : Trace acts B C) : Trace (f :: acts) A C

namespace Trace

def layer {acts : List Update} {A B : Label} (trace : Trace acts A B)
    (t : Fin (acts.length + 1)) : Label :=
  match trace with
  | .nil label => label
  | .cons (A := start) _ tail => Fin.cases start tail.layer t

@[simp] theorem layer_zero {acts : List Update} {A B : Label} (trace : Trace acts A B) :
    trace.layer 0 = A := by
  cases trace <;> rfl

@[simp] theorem layer_last {acts : List Update} {A B : Label} (trace : Trace acts A B) :
    trace.layer (Fin.last acts.length) = B := by
  induction trace with
  | nil => rfl
  | cons _ tail ih => exact ih

theorem layer_step {acts : List Update} {A B : Label} (trace : Trace acts A B)
    (t : Fin acts.length) :
    Follows acts[t.val] (trace.layer t.castSucc) (trace.layer t.succ) := by
  induction trace with
  | nil => exact Fin.elim0 t
  | @cons acts f A B C step tail ih =>
    refine Fin.cases ?_ ?_ t
    · change Follows f A (Fin.cases A tail.layer ((0 : Fin (acts.length + 1)).succ))
      simpa only [Fin.cases_succ, layer_zero] using step
    · intro j
      exact ih j

def append {left right : List Update} {A B C : Label}
    (head : Trace left A B) (tail : Trace right B C) : Trace (left ++ right) A C :=
  match head with
  | .nil _ => tail
  | .cons step rest => .cons step (rest.append tail)

def single {f : Update} {A B : Label} (step : Follows f A B) : Trace [f] A B :=
  .cons step (.nil B)

private theorem follows_identity (A : Label) : Follows id A A := fun _ => le_rfl

def scanHold {f : Update} {A : Label} (holds : Follows f A A) (tests : List Bool) :
    Trace (scan f tests) A A := by
  induction tests with
  | nil => exact .nil A
  | cons hit tests ih =>
    cases hit
    · exact .cons (follows_identity A) ih
    · exact .cons holds ih

def scanNone (f : Update) (A : Label) (tests : List Bool)
    (none : tests.any id = false) : Trace (scan f tests) A A := by
  induction tests with
  | nil => exact .nil A
  | cons hit tests ih =>
    cases hit
    · exact .cons (follows_identity A) (ih (by simpa using none))
    · simp at none

end Trace

private theorem entry_low : Follows entry low low := by
  intro q
  fin_cases q <;> decide

private theorem entry_zero : Follows entry low onlyZero := by
  intro q
  fin_cases q <;> decide

private theorem set_low : Follows setBit low low := by
  intro q
  fin_cases q <;> decide

private theorem expose_low : Follows expose low low := by
  intro q
  fin_cases q <;> decide

private theorem expose_zero : Follows expose onlyZero onlyZero := by
  intro q
  fin_cases q <;> decide

private theorem clear_low : Follows clearBit low low := by
  intro q
  fin_cases q <;> decide

private theorem clear_zero : Follows clearBit onlyZero onlyZero := by
  intro q
  fin_cases q <;> decide

private theorem clear_switch : Follows clearBit low onlyZero := by
  intro q
  fin_cases q <;> decide

private theorem exit_zero : Follows exit onlyZero low := by
  intro q
  fin_cases q <;> decide

/-- Either there is no witness, or the displayed split singles out a known witness. -/
inductive Pick : List Bool → Type
  | none {tests : List Bool} (empty : tests.any id = false) : Pick tests
  | found (before after : List Bool) : Pick (before ++ true :: after)

def blockTrace {tests : List Bool} (pick : Pick tests) : Trace (block tests) low low := by
  cases pick with
  | none empty =>
    have left := (Trace.single entry_zero).append
      ((Trace.scanNone setBit onlyZero _ empty).append (Trace.single expose_zero))
    have right := (Trace.scanHold clear_zero tests).append (Trace.single exit_zero)
    exact left.append right
  | found before after =>
    let tests := before ++ true :: after
    have left := (Trace.single entry_low).append
      ((Trace.scanHold set_low tests).append (Trace.single expose_low))
    have scanTrace := (Trace.scanHold clear_low before).append
      (Trace.cons clear_switch (Trace.scanHold clear_zero after))
    have right : Trace (secondHalf tests) low low := by
      simpa only [secondHalf, tests, scan, List.map_append, List.map_cons, ite_true] using
        scanTrace.append (Trace.single exit_zero)
    exact left.append right

inductive Picks : List (List Bool) → Type
  | nil : Picks []
  | cons {tests : List Bool} {rest : List (List Bool)} :
      Pick tests → Picks rest → Picks (tests :: rest)

def traces {all : List (List Bool)} (picks : Picks all) : Trace (blocks all) low low :=
  match picks with
  | .nil => .nil low
  | .cons pick rest => (blockTrace pick).append (traces rest)

def fromPicks {all : List (List Bool)} (picks : Picks all)
    (i : Fin ((blocks all).length + 1)) (word : LayeredWord 2) : Bool :=
  (traces picks).layer i (decode word)

/-- A selected witness for each populated block suffices to build a coherent cut. -/
theorem fromPicks_valid {all : List (List Bool)} (picks : Picks all) :
    LayeredGraphCut (graph (blocks all)) (fromPicks picks) := by
  constructor
  · intro word starts
    change ((traces picks).layer 0) (decode word) = true
    simpa [low, graph] using starts
  · intro word finishes
    change ((traces picks).layer (Fin.last (blocks all).length)) (decode word) = false
    simp only [Trace.layer_last, low, encode_decode]
    change word 1 = true at finishes
    simp [finishes]
  · intro i x y edge
    have next : (blocks all)[i.val] (decode x) = decode y := by
      exact of_decide_eq_true edge
    have le := (traces picks).layer_step i (decode x)
    rw [next] at le
    exact le

end PEqualNP.ResolutionCover.SliceComparator.OrderedCutFromWitness
