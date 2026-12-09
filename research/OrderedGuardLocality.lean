import OrderedGuardedReplay
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace PEqualNP.ResolutionCover.OrderedGuardLocality

open OrderedBinaryReplay (State)
open OrderedGrayGuards (Slots slot slot_nondecreasing)
open OrderedGuardedReplay (play play_fixes_top)

abbrev Bits (q : Nat) := Fin q → Bool
abbrev Letter := Option Bool

/-- A leaf gives the letter at this time slot. A query can choose its next
coordinate using all preceding replies. -/
inductive Decision (q : Nat) where
  | leaf (letter : Letter)
  | ask (index : Fin q) (no yes : Decision q)

def Decision.eval (input : Bits q) : Decision q → Letter
  | .leaf letter => letter
  | .ask i no yes => if input i then yes.eval input else no.eval input

def Decision.depth : Decision q → Nat
  | .leaf _ => 0
  | .ask _ no yes => max no.depth yes.depth + 1

/-- Only indices on the branch actually followed by the input are recorded. -/
def Decision.reads (input : Bits q) : Decision q → List (Fin q)
  | .leaf _ => []
  | .ask i no yes => i :: (if input i then yes.reads input else no.reads input)

private theorem reads_length_le_depth (tree : Decision q) (input : Bits q) :
    (tree.reads input).length ≤ tree.depth := by
  induction tree with
  | leaf _ => exact Nat.le_refl _
  | ask i no yes noIH yesIH =>
    cases head : input i
    · simpa [Decision.reads, Decision.depth, head] using
        Nat.succ_le_succ (noIH.trans (Nat.le_max_left no.depth yes.depth))
    · simpa [Decision.reads, Decision.depth, head] using
        Nat.succ_le_succ (yesIH.trans (Nat.le_max_right no.depth yes.depth))

def increment : Letter → ℤ
  | none => 0
  | some false => -1
  | some true => 1

def displacement (word : Slots) : ℤ := (word.map increment).sum

def scheduled (code : List (Decision q)) (input : Bits q) : Slots :=
  code.map (Decision.eval input)

private theorem play_monotone (word : Slots) {p q : State} (le : p ≤ q) :
    play word p ≤ play word q := by
  induction word generalizing p q with
  | nil => exact le
  | cons first rest ih => exact ih (slot_nondecreasing first p q le)

private theorem step_displacement_le (letter : Letter) :
    ∀ state : State, slot letter state < 3 →
      (state.val : ℤ) + increment letter ≤ (slot letter state).val := by
  cases letter with
  | none => decide
  | some up => cases up <;> decide

private theorem step_displacement_eq (letter : Letter) :
    ∀ state : State, state ≠ 0 → slot letter state < 3 →
      (state.val : ℤ) + increment letter = (slot letter state).val := by
  cases letter with
  | none => decide
  | some up => cases up <;> decide

private theorem next_lt_top (letter : Letter) (rest : Slots) (state : State)
    (terminal : play rest (slot letter state) < 3) :
    slot letter state < 3 := by
  by_contra hn
  have high : slot letter state = 3 := by
    apply Fin.ext
    have within := (slot letter state).isLt
    change ¬ (slot letter state).val < 3 at hn
    omega
  rw [high, play_fixes_top] at terminal
  exact (show ¬ (3 : State) < 3 by decide) terminal

/-- Bottom saturation can only raise the actual displacement relative to
the unreflected count as long as the terminal state is below the top. -/
theorem displacement_le (word : Slots) (state : State) (terminal : play word state < 3) :
    (state.val : ℤ) + displacement word ≤ (play word state).val := by
  induction word generalizing state with
  | nil => change (state.val : ℤ) + 0 ≤ state.val; omega
  | cons letter rest ih =>
    change play rest (slot letter state) < 3 at terminal
    have step := step_displacement_le letter state (next_lt_top letter rest state terminal)
    have tail := ih (slot letter state) terminal
    change (state.val : ℤ) + (increment letter + displacement rest) ≤
      (play rest (slot letter state)).val
    omega

/-- Distinct terminal rails prevent the high trajectory from reflecting at
the bottom. Its signed displacement is therefore exact. -/
theorem displacement_eq (word : Slots) (low high : State)
    (distinct : play word low < play word high) (terminal : play word high < 3) :
    (high.val : ℤ) + displacement word = (play word high).val := by
  induction word generalizing low high with
  | nil => change (high.val : ℤ) + 0 = high.val; omega
  | cons letter rest ih =>
    change play rest (slot letter low) < play rest (slot letter high) at distinct
    change play rest (slot letter high) < 3 at terminal
    have nonzero : high ≠ 0 := by
      intro zero
      have below : high ≤ low := by rw [zero]; exact Nat.zero_le _
      exact (not_le_of_gt distinct) (play_monotone rest (slot_nondecreasing letter _ _ below))
    have step := step_displacement_eq letter high nonzero (next_lt_top letter rest high terminal)
    have tail := ih (slot letter low) (slot letter high) distinct terminal
    change (high.val : ℤ) + (increment letter + displacement rest) =
      (play rest (slot letter high)).val
    omega

private def signBit (b : Bool) : ℤ := if b then -1 else 1

private def character (input : Bits q) : ℤ := ∏ i, signBit (input i)

private def flip (index : Fin q) (input : Bits q) : Bits q :=
  fun i => if i = index then !input i else input i

private theorem flip_involutive (i : Fin q) : Function.Involutive (flip i) := by
  intro input
  funext j
  by_cases eq : j = i <;> simp [flip, eq]

private theorem character_flip (input : Bits q) (i : Fin q) :
    character (flip i input) = -character input := by
  classical
  have signs : signBit (flip i input i) = -signBit (input i) := by
    cases h : input i <;> simp [flip, signBit, h]
  have rest : (∏ j ∈ Finset.univ.erase i, signBit (flip i input j)) =
      ∏ j ∈ Finset.univ.erase i, signBit (input j) := by
    apply Finset.prod_congr rfl
    intro j member
    simp [flip, Finset.ne_of_mem_erase member]
  unfold character
  rw [← Finset.mul_prod_erase Finset.univ (fun j => signBit (flip i input j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => signBit (input j)) (Finset.mem_univ i),
    signs, rest, Int.neg_mul]

private theorem cancel_flip (function : Bits q → ℤ) (i : Fin q)
    (signs : ∀ input, function (flip i input) = -function input) :
    ∑ input, function input = 0 := by
  classical
  have total : ∑ input, function (flip i input) = ∑ input, function input :=
    Equiv.sum_comp (flip_involutive i).toPerm function
  simp_rw [signs, Finset.sum_neg_distrib] at total
  omega

private def agrees (checks : List (Fin q × Bool)) (input : Bits q) : Bool :=
  checks.all fun check => input check.1 == check.2

private theorem agrees_flip (checks : List (Fin q × Bool)) (input : Bits q) (i : Fin q)
    (unused : i ∉ checks.map Prod.fst) : agrees checks (flip i input) = agrees checks input := by
  induction checks with
  | nil => rfl
  | cons check rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at unused
    simp only [agrees, List.all_cons]
    have equal : flip i input check.1 = input check.1 := by
      simp [flip, Ne.symm unused.1]
    rw [equal]
    congr 1
    exact ih unused.2

private theorem exists_unqueried (reads : List (Fin q)) (short : reads.toFinset.card < q) :
    ∃ i, i ∉ reads := by
  classical
  by_contra absent
  have all (i : Fin q) : i ∈ reads := by
    by_contra wrong
    exact absent ⟨i, wrong⟩
  have full : reads.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (all i)
  simp [full] at short

private def contribution (tree : Decision q) (checks : List (Fin q × Bool)) (input : Bits q) : ℤ :=
  if agrees checks input then character input * increment (tree.eval input) else 0

private theorem contribution_cancel (tree : Decision q) (checks : List (Fin q × Bool))
    (short : ∀ input, agrees checks input = true →
      ((checks.map Prod.fst) ++ tree.reads input).toFinset.card < q) :
    ∑ input, contribution tree checks input = 0 := by
  classical
  induction tree generalizing checks with
  | leaf letter =>
    by_cases feasible : ∃ input, agrees checks input = true
    · obtain ⟨input, accepted⟩ := feasible
      obtain ⟨i, unused⟩ := exists_unqueried (checks.map Prod.fst)
        (by simpa [Decision.reads] using short input accepted)
      apply cancel_flip _ i
      intro input
      simp only [contribution, agrees_flip checks input i unused, character_flip, Decision.eval]
      split <;> simp [Int.neg_mul]
    · have unreachable (input : Bits q) : agrees checks input = false := by
        cases answer : agrees checks input
        · rfl
        · exact False.elim (feasible ⟨input, answer⟩)
      simp [contribution, unreachable]
  | ask i no yes noIH yesIH =>
    have splitTerm (input : Bits q) : contribution (.ask i no yes) checks input =
        contribution no ((i, false) :: checks) input +
        contribution yes ((i, true) :: checks) input := by
      cases head : input i <;> simp [contribution, agrees, Decision.eval, head]
    have childShort (answer : Bool) (input : Bits q)
        (accepted : agrees ((i, answer) :: checks) input = true) :
        ((((i, answer) :: checks).map Prod.fst) ++
          (if answer then yes else no).reads input).toFinset.card < q := by
      have matched : input i = answer ∧ agrees checks input = true := by
        simpa [agrees] using accepted
      have same : ((((i, answer) :: checks).map Prod.fst) ++
          (if answer then yes else no).reads input).toFinset =
          (checks.map Prod.fst ++ (Decision.ask i no yes).reads input).toFinset := by
        ext j
        cases answer <;> simp [Decision.reads, matched.1]
      rw [same]
      exact short input matched.2
    simp_rw [splitTerm]
    rw [Finset.sum_add_distrib, noIH _ (by simpa using childShort false),
      yesIH _ (by simpa using childShort true), add_zero]

private theorem schedule_cancel (code : List (Decision q))
    (short : ∀ tree ∈ code, ∀ input, (tree.reads input).toFinset.card < q) :
    ∑ input, character input * displacement (scheduled code input) = 0 := by
  classical
  induction code with
  | nil => simp [scheduled, displacement]
  | cons tree rest ih =>
    have head := contribution_cancel tree [] (fun input _ => by
      simpa using short tree (by simp) input)
    simp only [contribution, agrees, List.all_nil, ite_true] at head
    have tail := ih fun s present => short s (List.mem_cons_of_mem tree present)
    change (∑ input, character input *
      (increment (tree.eval input) + displacement (scheduled rest input))) = 0
    simp only [Int.mul_add, Finset.sum_add_distrib, head, tail, add_zero]

/-- A word of idle, 0013 and 1233 letters cannot reset two rails only on an empty
row unless some indexed letter actually reads all q varying bits on one
input. Other raw bits may be fixed in the definition of the decision trees. -/
theorem local_eraser_reads_all_distinct {q : Nat} (positive : 0 < q) (code : List (Decision q))
    (low high outLow outHigh : State)
    (distinct : outLow < outHigh) (safe : outHigh < 3)
    (nonempty : ∀ input : Bits q, input ≠ (fun _ => false) →
      play (scheduled code input) low = outLow ∧ play (scheduled code input) high = outHigh)
    (empty : play (scheduled code (fun _ => false)) high = outLow) :
    ∃ tree ∈ code, ∃ input, q ≤ (tree.reads input).toFinset.card := by
  classical
  by_contra absent
  have short (tree) (present : tree ∈ code) (input : Bits q) :
      (tree.reads input).toFinset.card < q := by
    by_contra bound
    exact absent ⟨tree, present, input, Nat.le_of_not_gt bound⟩
  let origin : Bits q := fun _ => false
  let normal : ℤ := (outHigh.val : ℤ) - high.val
  have onNonempty (input : Bits q) (other : input ≠ origin) :
      displacement (scheduled code input) = normal := by
    obtain ⟨ll, hh⟩ := nonempty input other
    have diff := displacement_eq (scheduled code input) low high
      (by rw [ll, hh]; exact distinct) (by rw [hh]; exact safe)
    simp only [hh] at diff
    dsimp [normal]
    omega
  have shiftedZero : ∑ input : Bits q,
      character input * (displacement (scheduled code input) - normal) = 0 := by
    have disp := schedule_cancel code short
    let first : Fin q := ⟨0, positive⟩
    have constant : ∑ input : Bits q, character input * normal = 0 :=
      cancel_flip _ first fun input => by rw [character_flip, Int.neg_mul]
    simp only [Int.mul_sub, Finset.sum_sub_distrib, disp, constant, sub_zero]
  rw [Finset.sum_eq_single origin] at shiftedZero
  · have origin_sign : character origin = 1 := by simp [character, origin, signBit]
    rw [origin_sign, one_mul] at shiftedZero
    have gap := displacement_le (scheduled code origin) high
      (by rw [empty]; exact distinct.trans safe)
    rw [empty] at gap
    dsimp [normal] at shiftedZero
    have order : outLow.val < outHigh.val := distinct
    omega
  · intro input _ other
    simp [onNonempty input other]
  · intro missing
    exact False.elim (missing (Finset.mem_univ origin))

/-- A depth bound is a consequence of the lower bound on distinct reads. -/
theorem local_eraser_reads_all {q : Nat} (positive : 0 < q) (code : List (Decision q))
    (low high outLow outHigh : State)
    (distinct : outLow < outHigh) (safe : outHigh < 3)
    (nonempty : ∀ input : Bits q, input ≠ (fun _ => false) →
      play (scheduled code input) low = outLow ∧ play (scheduled code input) high = outHigh)
    (empty : play (scheduled code (fun _ => false)) high = outLow) :
    ∃ tree ∈ code, q ≤ tree.depth := by
  obtain ⟨tree, present, input, readsAll⟩ :=
    local_eraser_reads_all_distinct positive code low high outLow outHigh distinct safe nonempty empty
  exact ⟨tree, present, readsAll.trans ((List.toFinset_card_le _).trans
    (reads_length_le_depth tree input))⟩

end PEqualNP.ResolutionCover.OrderedGuardLocality
