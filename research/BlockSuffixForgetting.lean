import Mathlib

namespace PEqualNP.Research.BlockSuffixForgetting

abbrev State {s : ℕ} (Alphabet : Fin s → Type*) := (j : Fin s) → Alphabet j

def agreesBefore {s : ℕ} {Alphabet : Fin s → Type*} (k : ℕ)
    (x y : State Alphabet) : Prop :=
  ∀ j, j.val < k → x j = y j

def triangular {s : ℕ} {Alphabet : Fin s → Type*}
    (update : State Alphabet → State Alphabet) : Prop :=
  ∀ (j : Fin s) x y, agreesBefore (j.val + 1) x y → update x j = update y j

/-- Strictness is local to the supplied higher-prefix context. -/
def strictAt {s : ℕ} {Alphabet : Fin s → Type*} (k : ℕ)
    (update : State Alphabet → State Alphabet) (reference : State Alphabet) : Prop :=
  ∀ (j : Fin s) (_ : k ≤ j.val) x y,
    agreesBefore k reference x → agreesBefore j.val x y → update x j = update y j

abbrev Letter {s : ℕ} (Alphabet : Fin s → Type*) :=
  Bool × (State Alphabet → State Alphabet)

def run {s : ℕ} {Alphabet : Fin s → Type*} (letters : List (Letter Alphabet))
    (x : State Alphabet) : State Alphabet :=
  letters.foldl (fun state letter => letter.2 state) x

/-- A marked letter is strict only at the reference run's higher prefix at that slot. -/
def strictAlong {s : ℕ} {Alphabet : Fin s → Type*} (k : ℕ) :
    List (Letter Alphabet) → State Alphabet → Prop
  | [], _ => True
  | letter :: rest, x =>
    (letter.1 = true → strictAt k letter.2 x) ∧ strictAlong k rest (letter.2 x)

private theorem preserve {s k : ℕ} {Alphabet : Fin s → Type*}
    {update : State Alphabet → State Alphabet} (ordered : triangular update)
    {x y : State Alphabet} (same : agreesBefore k x y) :
    agreesBefore k (update x) (update y) := by
  intro j jBefore
  exact ordered j x y (fun i iBefore => same i (by omega))

private theorem extend {s k e : ℕ} {Alphabet : Fin s → Type*}
    {update : State Alphabet → State Alphabet} (ordered : triangular update)
    {x y : State Alphabet} (strict : strictAt k update x)
    (same : agreesBefore (k + e) x y) :
    agreesBefore (k + e + 1) (update x) (update y) := by
  intro j jBefore
  by_cases higher : j.val < k
  · exact ordered j x y (fun i iBefore => same i (by omega))
  · exact strict j (by omega) x y (fun _ _ => rfl) (fun i iBefore => same i (by omega))

theorem foldAgrees {s : ℕ} {Alphabet : Fin s → Type*} (k : ℕ)
    (letters : List (Letter Alphabet))
    (allTriangular : ∀ letter ∈ letters, triangular letter.2)
    (extra : ℕ) (x y : State Alphabet) (same : agreesBefore (k + extra) x y)
    (markedStrict : strictAlong k letters x) :
    agreesBefore (k + extra + letters.countP Prod.fst) (run letters x) (run letters y) := by
  induction letters generalizing extra x y with
  | nil => simpa [run] using same
  | cons letter rest ih =>
    have current := allTriangular letter (List.mem_cons_self ..)
    have later : ∀ next ∈ rest, triangular next.2 :=
      fun next member => allTriangular next (List.mem_cons_of_mem _ member)
    have nowStrict := markedStrict.1
    have laterStrict := markedStrict.2
    cases marked : letter.1 with
    | false =>
      simpa [run, List.countP_cons, marked] using
        ih later extra (letter.2 x) (letter.2 y) (preserve current same) laterStrict
    | true =>
      have oneMore : agreesBefore (k + (extra + 1)) (letter.2 x) (letter.2 y) := by
        simpa [Nat.add_assoc] using extend current (nowStrict marked) same
      simpa [run, List.countP_cons, marked, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih later (extra + 1) (letter.2 x) (letter.2 y) oneMore laterStrict

theorem suffixForgets {s : ℕ} {Alphabet : Fin s → Type*} (k : ℕ)
    (letters : List (Letter Alphabet))
    (allTriangular : ∀ letter ∈ letters, triangular letter.2)
    (enough : s ≤ k + letters.countP Prod.fst) (x y : State Alphabet)
    (same : agreesBefore k x y) (markedStrict : strictAlong k letters x) :
    run letters x = run letters y := by
  have agrees := foldAgrees k letters allTriangular 0 x y (by simpa using same) markedStrict
  funext j
  exact agrees j (by simpa using lt_of_lt_of_le j.isLt enough)

end PEqualNP.Research.BlockSuffixForgetting

#print axioms PEqualNP.Research.BlockSuffixForgetting.foldAgrees
#print axioms PEqualNP.Research.BlockSuffixForgetting.suffixForgets
