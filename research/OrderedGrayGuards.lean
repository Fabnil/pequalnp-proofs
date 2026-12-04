import OrderedBinaryReplay
import OrderedReplayProbe

namespace PEqualNP.ResolutionCover.OrderedGrayGuards

open OrderedBinaryReplay (State Update a b)
open OrderedSmallGenerators (run run_append)
open OrderedReplayProbe (IsCut label_of_probe_paths accepts_through_segment backwardCut_valid)

def letter (up : Bool) : Update := if up then b else a

def slot : Option Bool → Update
  | none => id
  | some up => letter up

abbrev Slots := List (Option Bool)

theorem slot_nondecreasing (s : Option Bool) : ∀ x y, x ≤ y → slot s x ≤ slot s y := by
  cases s with
  | none => exact fun _ _ le => le
  | some up => cases up <;> decide

theorem slot_fixes_top (s : Option Bool) : slot s 3 = 3 := by
  cases s with
  | none => rfl
  | some up => cases up <;> decide

theorem run_slots_erased (slots : Slots) (q : State) :
    run (slots.map slot) q = run ((slots.filterMap id).map letter) q := by
  induction slots generalizing q with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | none => exact ih q
    | some up => exact ih (letter up q)

def weightLetter (up : Bool) (weight : Nat) : Bool :=
  if weight % 2 = 0 then !up else up

def WeightPath (first : Nat) (tail : List Nat) (last : Nat) : Prop :=
  match tail with
  | [] => first = last
  | next :: rest => (first + 1 = next ∨ next + 1 = first) ∧ WeightPath next rest last

def keptLetters (up : Bool) (cap : Nat) (tail : List Nat) : List Bool :=
  (tail.filter fun weight => weight ≤ cap).map (weightLetter up)

private def Allowed (repeats : Bool) (first : Bool) (tail : List Bool) (last : Bool) : Prop :=
  match tail with
  | [] => first = last
  | next :: rest =>
    (next ≠ first ∨ (repeats = true ∧ next = false)) ∧ Allowed repeats next rest last

private theorem neighbor_changes_letter (up : Bool) {first next : Nat}
    (adjacent : first + 1 = next ∨ next + 1 = first) :
    weightLetter up next ≠ weightLetter up first := by
  have opposite : (next % 2 = 0) ↔ ¬ (first % 2 = 0) := by omega
  by_cases even : first % 2 = 0
  · have odd : ¬ next % 2 = 0 := fun h => opposite.mp h even
    cases up <;> simp [weightLetter, even, odd]
  · have nextEven := opposite.mpr even
    cases up <;> simp [weightLetter, even, nextEven]

private theorem kept_allowed (up : Bool) (cap : Nat) (capLetter : weightLetter up cap = false)
    (positive : 1 ≤ cap) (tail : List Nat) {current visible : Nat} (visibleBound : visible ≤ cap)
    (tracking : current = visible ∨ (cap < current ∧ visible = cap))
    (path : WeightPath current tail 1) :
    Allowed true (weightLetter up visible) (keptLetters up cap tail) up := by
  induction tail generalizing current visible with
  | nil =>
    change current = 1 at path
    have atOne : visible = 1 := by omega
    simp [keptLetters, Allowed, atOne, weightLetter]
  | cons next rest ih =>
    have adjacent := path.1
    have remaining := path.2
    by_cases bounded : next ≤ cap
    · have step : weightLetter up next ≠ weightLetter up visible ∨
          (true = true ∧ weightLetter up next = false) := by
        rcases tracking with atVisible | ⟨above, onCap⟩
        · subst current
          exact Or.inl (neighbor_changes_letter up adjacent)
        · have nextOnCap : next = cap := by omega
          exact Or.inr ⟨rfl, nextOnCap ▸ capLetter⟩
      simpa [keptLetters, bounded, Allowed] using
        And.intro step (ih bounded (Or.inl rfl) remaining)
    · have onCap : visible = cap := by omega
      simpa [keptLetters, bounded] using
        ih visibleBound (Or.inr ⟨by omega, onCap⟩) remaining

private theorem all_kept_alternate (up : Bool) (cap : Nat) (tail : List Nat) {first : Nat}
    (path : WeightPath first tail 1) (within : ∀ weight ∈ tail, weight ≤ cap) :
    Allowed false (weightLetter up first) (keptLetters up cap tail) up := by
  induction tail generalizing first with
  | nil =>
    change first = 1 at path
    simp [keptLetters, Allowed, path, weightLetter]
  | cons next rest ih =>
    have bounded := within next List.mem_cons_self
    have step : weightLetter up next ≠ weightLetter up first ∨
        (false = true ∧ weightLetter up next = false) :=
      Or.inl (neighbor_changes_letter up path.1)
    simpa [keptLetters, bounded, Allowed] using
      And.intro step (ih path.2 fun w present => within w (List.mem_cons_of_mem _ present))

private def reference (initial previous : Bool) (q : State) : State :=
  if previous = initial then letter initial q else letter previous (letter initial q)

private theorem reference_step : ∀ initial previous next q,
    (next ≠ previous ∨ next = false) →
      letter next (reference initial previous q) ≤ reference initial next q := by decide

private theorem reference_flip : ∀ initial previous next q,
    next ≠ previous →
      letter next (reference initial previous q) = reference initial next q := by decide

private theorem allowed_dominates (initial : Bool) (q : State) (tail : List Bool)
    {previous : Bool} {current : State} (bound : current ≤ reference initial previous q)
    (allowed : Allowed true previous tail initial) :
    run (tail.map letter) current ≤ letter initial q := by
  induction tail generalizing previous current with
  | nil =>
    change previous = initial at allowed
    simpa [run, allowed, reference] using bound
  | cons next rest ih =>
    have stepped := slot_nondecreasing (some next) _ _ bound
    have legal := allowed.1.elim Or.inl (fun same => Or.inr same.2)
    have below : letter next current ≤ reference initial next q :=
      Nat.le_trans stepped (reference_step initial previous next q legal)
    exact ih below allowed.2

private theorem alternating_exact (initial : Bool) (q : State) (tail : List Bool)
    {previous : Bool} (allowed : Allowed false previous tail initial) :
    run (tail.map letter) (reference initial previous q) = letter initial q := by
  induction tail generalizing previous with
  | nil =>
    change previous = initial at allowed
    simp [run, allowed, reference]
  | cons next rest ih =>
    have flip : next ≠ previous := allowed.1.elim id (fun bad => by cases bad.1)
    change run (rest.map letter) (letter next (reference initial previous q)) = _
    rw [reference_flip initial previous next q flip]
    exact ih allowed.2

/-- Delete the weights above the cap from a unit-step path that starts and
ends at one. A skipped segment can only create a repeated down letter.
The result is exact whenever the cap discards no weights. -/
theorem truncated_guard (up : Bool) (cap : Nat) (capLetter : weightLetter up cap = false)
    (positive : 1 ≤ cap) (tail : List Nat) (path : WeightPath 1 tail 1) (q : State) :
    let actual := (up :: keptLetters up cap tail).map letter
    run actual q ≤ letter up q ∧
      ((∀ weight ∈ tail, weight ≤ cap) → run actual q = letter up q) := by
  change run ((keptLetters up cap tail).map letter) (letter up q) ≤ letter up q ∧
    ((∀ weight ∈ tail, weight ≤ cap) →
      run ((keptLetters up cap tail).map letter) (letter up q) = letter up q)
  have bounded : letter up q ≤ reference up up q := by simp [reference]
  refine ⟨allowed_dominates up q _ bounded (kept_allowed up cap capLetter positive tail
    positive (Or.inl rfl) path), ?_⟩
  intro within
  have exactRun := alternating_exact up q _ (all_kept_alternate up cap tail path within)
  simpa [reference, weightLetter] using exactRun

end PEqualNP.ResolutionCover.OrderedGrayGuards
