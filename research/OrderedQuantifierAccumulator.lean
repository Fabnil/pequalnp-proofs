import Std

namespace PEqualNP.ResolutionCover.OrderedQuantifierAccumulator

def LexLE : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as, b :: bs => (a = false ∧ b = true) ∨ (a = b ∧ LexLE as bs)
  | _, _ => False

theorem LexLE.refl (word : List Bool) : LexLE word word := by
  induction word with
  | nil => trivial
  | cons b bs ih => exact Or.inr ⟨rfl, ih⟩

/-- Retain the first absorbing entry and restore the neutral suffix. -/
def normalize : List Bool → List Bool → List Bool
  | [], _ => []
  | n :: ns, [] => n :: ns
  | n :: ns, b :: bs => if b = n then b :: normalize ns bs else b :: ns

def flipAt : List Bool → Nat → List Bool
  | [], _ => []
  | n :: ns, 0 => (!n) :: ns
  | n :: ns, j + 1 => n :: flipAt ns j

/-- A word of length k normalizes to one of k+1 representatives. -/
theorem normalize_is_flipAt (neutral word : List Bool)
    (length : word.length = neutral.length) :
    ∃ j ≤ neutral.length, normalize neutral word = flipAt neutral j := by
  induction neutral generalizing word with
  | nil => exact ⟨0, Nat.le_refl 0, rfl⟩
  | cons n ns ih =>
    cases word with
    | nil => simp at length
    | cons b bs =>
      have tailLength : bs.length = ns.length := Nat.succ.inj length
      by_cases same : b = n
      · obtain ⟨j, bound, tail⟩ := ih bs tailLength
        exact ⟨j + 1, Nat.succ_le_succ bound, by simp [normalize, flipAt, same, tail]⟩
      · have opposite : b = !n := by cases b <;> cases n <;> simp_all
        exact ⟨0, Nat.zero_le _, by simp [normalize, flipAt, opposite]⟩

theorem normalize_mono (neutral left right : List Bool)
    (leftLen : left.length = neutral.length) (rightLen : right.length = neutral.length)
    (ordered : LexLE left right) :
    LexLE (normalize neutral left) (normalize neutral right) := by
  induction neutral generalizing left right with
  | nil => trivial
  | cons n ns ih =>
    cases left with
    | nil => simp at leftLen
    | cons a as =>
      cases right with
      | nil => simp at rightLen
      | cons b bs =>
        simp only [normalize]
        rcases ordered with first | ⟨rfl, rest⟩
        · split <;> split <;> exact Or.inl first
        · by_cases same : a = n
          · simp only [same, ite_true]
            exact Or.inr ⟨rfl, ih as bs (Nat.succ.inj leftLen) (Nat.succ.inj rightLen) rest⟩
          · simp only [same, ite_false]
            exact LexLE.refl _

def combine (neutral a b : Bool) : Bool :=
  if neutral then a && b else a || b

private theorem combine_absorbed (neutral a b : Bool) (absorbed : a ≠ neutral) :
    combine neutral a b = a := by
  cases neutral <;> cases a <;> cases b <;> simp_all [combine]

def foldAt : Nat → List Bool → List Bool → List Bool
  | 0, n :: ns, a :: b :: _ => combine n a b :: ns
  | j + 1, _ :: ns, a :: as => a :: foldAt j ns as
  | _, _, word => word

private theorem combine_lex (neutral a₀ a₁ b₀ b₁ : Bool)
    (ordered : (a₀ = false ∧ b₀ = true) ∨
      (a₀ = b₀ ∧ ((a₁ = false ∧ b₁ = true) ∨ a₁ = b₁))) :
    (combine neutral a₀ a₁ = false ∧ combine neutral b₀ b₁ = true) ∨
      combine neutral a₀ a₁ = combine neutral b₀ b₁ := by
  cases neutral <;> cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> simp_all [combine]

theorem foldAt_mono (j : Nat) (neutral left right : List Bool)
    (leftLen : left.length = neutral.length) (rightLen : right.length = neutral.length)
    (bound : j + 1 < neutral.length) (ordered : LexLE left right) :
    LexLE (foldAt j neutral left) (foldAt j neutral right) := by
  induction j generalizing neutral left right with
  | zero =>
    cases neutral with
    | nil => simp at bound
    | cons n ns =>
      cases left with
      | nil => simp at leftLen
      | cons a as =>
        cases right with
        | nil => simp at rightLen
        | cons b bs =>
          cases as with
          | nil =>
            simp at leftLen
            simp [leftLen] at bound
          | cons a' as =>
            cases bs with
            | nil =>
              simp at rightLen
              simp [rightLen] at bound
            | cons b' bs =>
              have input : (a = false ∧ b = true) ∨
                  (a = b ∧ ((a' = false ∧ b' = true) ∨ a' = b')) := by
                rcases ordered with h | ⟨ab, lo | ⟨ab', _⟩⟩
                · exact Or.inl h
                · exact Or.inr ⟨ab, Or.inl lo⟩
                · exact Or.inr ⟨ab, Or.inr ab'⟩
              rcases combine_lex n a a' b b' input with h | h
              · exact Or.inl h
              · exact Or.inr ⟨h, LexLE.refl ns⟩
  | succ j ih =>
    cases neutral with
    | nil => simp at bound
    | cons n ns =>
      cases left with
      | nil => simp at leftLen
      | cons a as =>
        cases right with
        | nil => simp at rightLen
        | cons b bs =>
          rcases ordered with h | ⟨ab, rest⟩
          · exact Or.inl h
          · exact Or.inr ⟨ab, ih ns as bs (Nat.succ.inj leftLen)
              (Nat.succ.inj rightLen) (Nat.lt_of_succ_lt_succ bound) rest⟩

/-- The compressed state suffices to perform any of the scheduled folds. -/
theorem normalize_foldAt (j : Nat) (neutral word : List Bool)
    (length : word.length = neutral.length) (bound : j + 1 < neutral.length) :
    normalize neutral (foldAt j neutral (normalize neutral word)) =
      normalize neutral (foldAt j neutral word) := by
  induction j generalizing neutral word with
  | zero =>
    cases neutral with
    | nil => simp at bound
    | cons n ns =>
      cases ns with
      | nil => simp at bound
      | cons n' ns =>
        cases word with
        | nil => simp at length
        | cons a as =>
          cases as with
          | nil => simp at length
          | cons b bs =>
            by_cases head : a = n
            · by_cases next : b = n' <;> simp [normalize, foldAt, head, next]
            · simp [normalize, foldAt, head, combine_absorbed n a _ head]
  | succ j ih =>
    cases neutral with
    | nil => simp at bound
    | cons n ns =>
      cases word with
      | nil => simp at length
      | cons a as =>
        by_cases head : a = n
        · simp [normalize, foldAt, head, ih ns as (Nat.succ.inj length)
            (Nat.lt_of_succ_lt_succ bound)]
        · simp [normalize, foldAt, head]

def pushLast : List Bool → List Bool → Bool → List Bool
  | [n], [a], bit => [combine n a bit]
  | _ :: ns, a :: as, bit => a :: pushLast ns as bit
  | _, word, _ => word

theorem pushLast_mono (neutral left right : List Bool) (bit : Bool)
    (leftLen : left.length = neutral.length) (rightLen : right.length = neutral.length)
    (ordered : LexLE left right) :
    LexLE (pushLast neutral left bit) (pushLast neutral right bit) := by
  induction neutral generalizing left right with
  | nil => exact ordered
  | cons n ns ih =>
    cases left with
    | nil => simp at leftLen
    | cons a as =>
      cases right with
      | nil => simp at rightLen
      | cons b bs =>
        cases ns with
        | nil =>
          have emptyA : as = [] := List.length_eq_zero_iff.mp (Nat.succ.inj leftLen)
          have emptyB : bs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj rightLen)
          subst as
          subst bs
          have input : (a = false ∧ b = true) ∨
              (a = b ∧ ((bit = false ∧ bit = true) ∨ bit = bit)) := by
            rcases ordered with h | ⟨ab, _⟩
            · exact Or.inl h
            · exact Or.inr ⟨ab, Or.inr rfl⟩
          rcases combine_lex n a bit b bit input with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, trivial⟩
        | cons m ms =>
          rcases ordered with h | ⟨ab, rest⟩
          · exact Or.inl h
          · exact Or.inr ⟨ab, ih as bs (Nat.succ.inj leftLen) (Nat.succ.inj rightLen) rest⟩

theorem normalize_pushLast (neutral word : List Bool) (bit : Bool)
    (length : word.length = neutral.length) :
    normalize neutral (pushLast neutral (normalize neutral word) bit) =
      normalize neutral (pushLast neutral word bit) := by
  induction neutral generalizing word with
  | nil => rfl
  | cons n ns ih =>
    cases word with
    | nil => simp at length
    | cons a as =>
      cases ns with
      | nil =>
        have empty : as = [] := List.length_eq_zero_iff.mp (Nat.succ.inj length)
        subst as
        by_cases head : a = n <;> simp [normalize, pushLast, head]
      | cons m ms =>
        by_cases head : a = n
        · simp [normalize, pushLast, head, ih as (Nat.succ.inj length)]
        · simp [normalize, pushLast, head]

end PEqualNP.ResolutionCover.OrderedQuantifierAccumulator
