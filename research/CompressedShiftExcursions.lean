import Mathlib

namespace CompressedShiftExcursions

/-- The signed sum and the smallest and largest prefix sums of a word,
including its initial empty prefix. -/
structure Envelope where
  total : ℤ
  low : ℤ
  high : ℤ
  deriving DecidableEq

def append (a b : Envelope) : Envelope :=
  ⟨a.total + b.total, min a.low (a.total + b.low), max a.high (a.total + b.high)⟩

def empty : Envelope := ⟨0, 0, 0⟩
def pulse : Envelope := ⟨0, 0, 1⟩

/-- In the two-letter alphabet the inactive choice is UD in both slots.
An active choice surrounds the child by UU and DD. -/
def surround (b : Bool) (e : Envelope) : Envelope :=
  if b then append (append ⟨2, 0, 2⟩ e) ⟨-2, -2, 0⟩
  else append (append pulse e) pulse

theorem surround_exact (b : Bool) (h : ℤ) (positive : 1 ≤ h) :
    surround b ⟨0, 0, h⟩ = ⟨0, 0, h + if b then 2 else 0⟩ := by
  cases b
  · simp [surround, append, pulse, max_eq_right positive, max_eq_left positive]
  · have nonneg : 0 ≤ h := by omega
    simp [surround, append, add_comm 2 h, nonneg]

def select (bs : List Bool) (e : Envelope) : Envelope :=
  match bs with
  | [] => empty
  | b :: rest => append (surround b e) (select rest e)

private theorem max_guard_scores (h : ℤ) (b c : Bool) :
    max (h + if b then 2 else 0) (h + if c then 2 else 0) =
      h + if b || c then 2 else 0 := by
  cases b <;> cases c <;> simp

theorem select_exact (bs : List Bool) (h : ℤ) (positive : 1 ≤ h)
    (nonempty : bs ≠ []) :
    select bs ⟨0, 0, h⟩ = ⟨0, 0, h + if bs.any id then 2 else 0⟩ := by
  induction bs with
  | nil => exact (nonempty rfl).elim
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [select, surround_exact b h positive, empty, append, List.any_cons,
        List.any_nil, Bool.or_false, id_eq, add_zero, min_self]
      congr 1
      have bound : 0 ≤ h + (if b then 2 else 0) := by cases b <;> simp <;> omega
      exact max_eq_left bound
    | cons c cs =>
      have recEq := ih (by simp)
      change append (surround b ⟨0, 0, h⟩) (select (c :: cs) ⟨0, 0, h⟩) = _
      rw [recEq]
      rw [surround_exact b h positive]
      simp only [append, add_zero, zero_add, min_self, List.any_cons, id_eq]
      exact congrArg (Envelope.mk 0 0) (max_guard_scores h b (c || cs.any id))

def clock : List (List Bool) → Envelope
  | [] => pulse
  | bs :: rest => select bs (clock rest)

theorem clock_exact (tests : List (List Bool)) (nonempty : ∀ bs ∈ tests, bs ≠ []) :
    clock tests = ⟨0, 0, 2 * ((tests.filter fun bs => bs.any id).length : ℤ) + 1⟩ := by
  induction tests with
  | nil => rfl
  | cons bs rest ih =>
    have hb := nonempty bs List.mem_cons_self
    have hr : ∀ l ∈ rest, l ≠ [] := fun l hl => nonempty l (List.mem_cons_of_mem _ hl)
    have h : 1 ≤ 2 * ((rest.filter fun l => l.any id).length : ℤ) + 1 := by omega
    simp only [clock]
    rw [ih hr, select_exact bs _ h hb]
    cases he : bs.any id
    · simp [he]
    · simp [he]
      omega

end CompressedShiftExcursions
