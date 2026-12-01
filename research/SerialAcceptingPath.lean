import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.GlobalSchaeferTime

/-- The asymmetric recurrence has one seed at each internal node and leaf. -/
inductive SerialTest (α : Type*) : ℕ → Type _
  | leaf : α → SerialTest α 0
  | fork {d : ℕ} : SerialTest α d → SerialTest α d → α → SerialTest α (d + 1)

namespace SerialTest

variable {α : Type*}

def eval (seed : α → Bool) : {d : ℕ} → SerialTest α d → Bool
  | _, .leaf a => seed a
  | _, .fork l r a => eval seed r || (eval seed l && seed a)

def acceptsPath (seed : α → Bool) :
    {d : ℕ} → SerialTest α d → (ℕ → Bool) → Bool
  | _, .leaf a, _ => seed a
  | _, .fork l r a, path =>
    if path 0 then acceptsPath seed r (fun j => path (j + 1))
    else acceptsPath seed l (fun j => path (j + 1)) && seed a

def seedAt : {d : ℕ} → SerialTest α d → ℕ → (ℕ → Bool) → α
  | _, .leaf a, _, _ => a
  | _, .fork _ _ a, 0, _ => a
  | _, .fork l r _, j + 1, path =>
    if path 0 then seedAt r j (fun i => path (i + 1))
    else seedAt l j (fun i => path (i + 1))

/-- One accepting branch needs the leaf seed and the seeds at left choices. -/
theorem acceptsPath_iff (seed : α → Bool) {d : ℕ} (tree : SerialTest α d)
    (path : ℕ → Bool) :
    acceptsPath seed tree path = true ↔
      ∀ j ≤ d, (j = d ∨ path j = false) → seed (seedAt tree j path) = true := by
  induction tree generalizing path with
  | leaf a =>
    constructor
    · intro h j hj _
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa [this, seedAt, acceptsPath] using h
    · intro h
      exact h 0 (by simp) (Or.inl rfl)
  | @fork d l r a hl hr =>
    cases root : path 0
    · simp only [acceptsPath, root, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff, hl]
      constructor
      · rintro ⟨h, ha⟩ j hj required
        cases j with
        | zero => exact ha
        | succ j =>
          simpa only [seedAt, root, Bool.false_eq_true, ite_false] using
            h j (Nat.le_of_succ_le_succ hj)
              (required.elim (fun e => Or.inl (Nat.succ.inj e)) Or.inr)
      · intro h
        refine ⟨?_, h 0 (Nat.zero_le _) (Or.inr root)⟩
        intro j hj required
        simpa only [seedAt, root, Bool.false_eq_true, ite_false] using
          h (j + 1) (Nat.succ_le_succ hj)
            (required.elim (fun e => Or.inl (congrArg Nat.succ e)) Or.inr)
    · simp only [acceptsPath, root, ite_true, hr]
      constructor
      · intro h j hj required
        cases j with
        | zero => simp [root] at required
        | succ j =>
          simpa only [seedAt, root, ite_true] using
            h j (Nat.le_of_succ_le_succ hj)
              (required.elim (fun e => Or.inl (Nat.succ.inj e)) Or.inr)
      · intro h j hj required
        simpa only [seedAt, root, ite_true] using
          h (j + 1) (Nat.succ_le_succ hj)
            (required.elim (fun e => Or.inl (congrArg Nat.succ e)) Or.inr)

theorem seedAt_congr_prefix {d : ℕ} (tree : SerialTest α d) (j : ℕ)
    {p q : ℕ → Bool} (agree : ∀ i < j, p i = q i) :
    seedAt tree j p = seedAt tree j q := by
  induction tree generalizing p q j with
  | leaf a => rfl
  | fork l r a hl hr =>
    cases j with
    | zero => rfl
    | succ j =>
      have root : p 0 = q 0 := agree 0 (Nat.zero_lt_succ _)
      have tail : ∀ i < j, p (i + 1) = q (i + 1) := fun i hi => agree _ (Nat.succ_lt_succ hi)
      simp only [seedAt, root]
      rw [hl j tail, hr j tail]

/-- A rotating table for depth j can read its seed from the low j bits. -/
theorem seedAt_mod_two_pow {d : ℕ} (tree : SerialTest α d) (j r : ℕ) :
    seedAt tree j r.testBit = seedAt tree j (r % 2 ^ j).testBit := by
  apply seedAt_congr_prefix
  intro i below
  simp [below]

private theorem atClock_fork (seed : α → Bool) {d : ℕ} (l r : SerialTest α d)
    (a : α) (clock : ℕ) :
    acceptsPath seed (.fork l r a) clock.testBit =
      if clock.testBit 0 then acceptsPath seed r (clock / 2).testBit
      else acceptsPath seed l (clock / 2).testBit && seed a := by
  simp only [acceptsPath, Nat.testBit_add_one]

theorem eval_iff_accepting_clock (seed : α → Bool) {d : ℕ} (tree : SerialTest α d) :
    eval seed tree = true ↔ ∃ clock < 2 ^ d, acceptsPath seed tree clock.testBit = true := by
  induction tree with
  | leaf a =>
    constructor
    · intro yes
      exact ⟨0, by simp, yes⟩
    · rintro ⟨_, _, yes⟩
      exact yes
  | @fork d l r a hl hr =>
    simp only [eval, Bool.or_eq_true_iff, Bool.and_eq_true_iff]
    constructor
    · rintro (right | ⟨left, pass⟩)
      · rcases hr.mp right with ⟨clock, bound, yes⟩
        refine ⟨2 * clock + 1, by rw [Nat.pow_succ]; omega, ?_⟩
        have low : (2 * clock + 1).testBit 0 = true := by
          rw [Nat.testBit_zero]
          exact decide_eq_true (by omega)
        rw [atClock_fork, low]
        simpa only [ite_true, show (2 * clock + 1) / 2 = clock by omega] using yes
      · rcases hl.mp left with ⟨clock, bound, yes⟩
        refine ⟨2 * clock, by rw [Nat.pow_succ]; omega, ?_⟩
        have low : (2 * clock).testBit 0 = false := by
          rw [Nat.testBit_zero]
          exact decide_eq_false (by omega)
        rw [atClock_fork, low]
        simpa only [Bool.false_eq_true, ite_false, show 2 * clock / 2 = clock by omega,
          Bool.and_eq_true_iff] using And.intro yes pass
    · rintro ⟨clock, bound, yes⟩
      have tail : clock / 2 < 2 ^ d := by rw [Nat.pow_succ] at bound; omega
      rw [atClock_fork] at yes
      cases low : clock.testBit 0
      · simp only [low, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff] at yes
        exact Or.inr ⟨hl.mpr ⟨clock / 2, tail, yes.1⟩, yes.2⟩
      · simp only [low, ite_true] at yes
        exact Or.inl (hr.mpr ⟨clock / 2, tail, yes⟩)

theorem eval_iff_clock_seed_tests (seed : α → Bool) {d : ℕ} (tree : SerialTest α d) :
    eval seed tree = true ↔
      ∃ clock < 2 ^ d, ∀ j ≤ d, (j = d ∨ clock.testBit j = false) →
        seed (seedAt tree j (clock % 2 ^ j).testBit) = true := by
  simp only [eval_iff_accepting_clock, acceptsPath_iff, ← seedAt_mod_two_pow]

end SerialTest
end PEqualNP.GlobalSchaeferTime
