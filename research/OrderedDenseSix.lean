import OrderedReplayProbe
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.ResolutionCover.OrderedDenseSix

open OrderedSmallGenerators (Map Row f g h)
open OrderedReplayProbe (schedule leftSteps selectLabel)

abbrev Physical := Fin 6

def down : Physical → Physical := ![0, 0, 1, 2, 3, 5]
def up : Physical → Physical := ![1, 3, 4, 4, 5, 5]

/-- Every physical slot is one of two nonidentity maps. -/
def step (letter : Bool) : Physical → Physical := if letter then up else down

theorem physical_transitions : ∀ (letter : Bool), (∃ q, step letter q ≠ q) ∧
    (∀ x y, x ≤ y → step letter x ≤ step letter y) := by decide

def embed : Fin 4 → Physical := ![0, 1, 2, 5]

inductive Letter where
  | idle
  | clearLow
  | lowerMiddle
  | advance

def effect : Letter → Map
  | .idle => id
  | .clearLow => f
  | .lowerMiddle => g
  | .advance => h

/-- True denotes the upward letter. The words are chronological. -/
def code : Letter → List Bool
  | .idle => [true, false, false, true, false, false, true, false, false]
  | .clearLow => [false, true, false, false, true, false, false, true, false]
  | .lowerMiddle => [true, false, false, true, false, true, false, false, false]
  | .advance => [true, true, false, false, false, true, true, false, false]

def play (steps : List Bool) (initial : Physical) : Physical :=
  steps.foldl (fun q letter => step letter q) initial

private theorem play_append (left right : List Bool) (q : Physical) :
    play (left ++ right) q = play right (play left q) := by
  simp only [play, List.foldl_append]

theorem code_acts (letter : Letter) :
    ∀ q : Fin 4, play (code letter) (embed q) = embed (effect letter q) := by
  cases letter <;> decide

theorem code_length (letter : Letter) : (code letter).length = 9 := by
  cases letter <;> rfl

def expand (word : List Letter) : List Bool := word.flatMap code

theorem expand_length (word : List Letter) : (expand word).length = 9 * word.length := by
  induction word with
  | nil => rfl
  | cons letter tail ih =>
    change (code letter ++ expand tail).length = 9 * (letter :: tail).length
    rw [List.length_append, code_length, ih]
    simp [Nat.mul_succ, Nat.add_comm]

theorem trajectory (word : List Letter) (q : Fin 4) :
    play (expand word) (embed q) = embed (OrderedSmallGenerators.run (word.map effect) q) := by
  induction word generalizing q with
  | nil => rfl
  | cons letter tail ih =>
    change play (code letter ++ expand tail) (embed q) =
      embed (OrderedSmallGenerators.run (tail.map effect) (effect letter q))
    rw [play_append, code_acts, ih]

def Follows (steps : List Bool) (offset : Nat) (cut : Nat → Physical → Bool) : Prop :=
  ∀ (i : Nat) (within : i < steps.length) (q : Physical),
    cut (offset + i) q = true →
      cut (offset + i + 1) (step (steps[i]'within) q) = true

def IsCut (steps : List Bool) (cut : Nat → Physical → Bool) : Prop :=
  cut 0 0 = true ∧ cut steps.length 5 = false ∧ Follows steps 0 cut

private theorem follows_left {left right : List Bool} {offset : Nat}
    {cut : Nat → Physical → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows left offset cut := by
  intro i within q yes
  have bound : i < (left ++ right).length := by simp only [List.length_append]; omega
  simpa only [List.getElem_append_left within] using whole i bound q yes

private theorem follows_right {left right : List Bool} {offset : Nat}
    {cut : Nat → Physical → Bool} (whole : Follows (left ++ right) offset cut) :
    Follows right (offset + left.length) cut := by
  intro i within q yes
  have bound : left.length + i < (left ++ right).length := by
    simpa only [List.length_append, Nat.add_lt_add_iff_left] using within
  have atIndex : (left ++ right)[left.length + i]'bound = right[i]'within := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have next := whole (left.length + i) bound q (by simpa only [Nat.add_assoc] using yes)
  simpa only [Nat.add_assoc, atIndex] using next

private theorem accepts_through (steps : List Bool) (offset : Nat) (cut : Nat → Physical → Bool)
    (follows : Follows steps offset cut) (q : Physical) (yes : cut offset q = true) :
    cut (offset + steps.length) (play steps q) = true := by
  induction steps generalizing offset q with
  | nil => simpa [play] using yes
  | cons letter tail ih =>
    have next : cut (offset + 1) (step letter q) = true := by
      have edge := follows 0 (by simp) q (by simpa only [Nat.add_zero] using yes)
      change cut (offset + 0 + 1) (step letter q) = true at edge
      simpa only [Nat.add_zero] using edge
    have rest : Follows tail (offset + 1) cut :=
      follows_right (left := [letter]) (right := tail) follows
    simpa [play, Nat.add_assoc, Nat.add_comm 1 tail.length] using
      ih (offset + 1) rest (step letter q) next

def restrict (cut : Nat → Physical → Bool) (t : Nat) (q : Fin 4) : Bool :=
  cut (9 * t) (embed q)

private theorem restrict_follows (word : List Letter) {offset : Nat}
    {cut : Nat → Physical → Bool} (valid : Follows (expand word) (9 * offset) cut) :
    OrderedReplayProbe.Follows (word.map effect) offset (restrict cut) := by
  induction word generalizing offset with
  | nil =>
    intro i within _ _
    simp at within
  | cons letter tail ih =>
    change Follows (code letter ++ expand tail) (9 * offset) cut at valid
    have rest : Follows (expand tail) (9 * (offset + 1)) cut := by
      simpa only [code_length, Nat.mul_add, Nat.mul_one] using follows_right valid
    intro i within q yes
    cases i with
    | zero =>
      have start : cut (9 * offset) (embed q) = true := by
        simpa [restrict] using yes
      have next := accepts_through _ _ _ (follows_left valid) _ start
      rw [code_length, code_acts] at next
      simpa [restrict, Nat.mul_add] using next
    | succ i =>
      have inside : i < (tail.map effect).length := by simpa using within
      have time : offset + i.succ = (offset + 1) + i := by omega
      have start : restrict cut ((offset + 1) + i) q = true := by
        simpa only [time] using yes
      have next := ih rest i inside q start
      change restrict cut (offset + i.succ + 1) (((tail.map effect)[i]'inside) q) = true
      simpa only [time] using next

/-- Restriction to the embedded states at nine-step boundaries is coherent. -/
theorem restrict_is_cut (word : List Letter) {cut : Nat → Physical → Bool}
    (valid : IsCut (expand word) cut) : OrderedReplayProbe.IsCut (word.map effect) (restrict cut) := by
  refine ⟨valid.1, ?_, restrict_follows word valid.2.2⟩
  have terminal := valid.2.1
  rw [expand_length] at terminal
  simpa [restrict, embed] using terminal

def backwardCut (steps : List Bool) (t : Nat) (q : Physical) : Bool :=
  decide (play (steps.drop t) q ≠ 5)

theorem physical_cut_exists {steps : List Bool} (safe : play steps 0 = 0) :
    ∃ cut, IsCut steps cut := by
  refine ⟨backwardCut steps, ?_, ?_, ?_⟩
  · simp [backwardCut, safe]
  · simp [backwardCut, play]
  · intro t within q atState
    simp only [backwardCut, Nat.zero_add] at atState ⊢
    rw [List.drop_eq_getElem_cons within] at atState
    exact atState

/-- Dense encoding preserves the earlier replay's forced probe. -/
theorem dense_replay_forces_probe (before : List (List Row)) (rows : List Row)
    (after : List (List Row)) (word : List Letter)
    (decoded : word.map effect = schedule before rows after)
    {cut : Nat → Physical → Bool} (valid : IsCut (expand word) cut) :
    cut (9 * (leftSteps before rows).length) (embed 1) = selectLabel rows := by
  have restricted := restrict_is_cut word valid
  rw [decoded] at restricted
  exact OrderedReplayProbe.schedule_forced before rows after (restrict cut) restricted

end PEqualNP.ResolutionCover.OrderedDenseSix
