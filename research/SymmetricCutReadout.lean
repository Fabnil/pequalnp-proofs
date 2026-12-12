import Mathlib

namespace PEqualNP.Research.SymmetricCutReadout

def mark (B : ℕ → Bool) (v : ℕ) : ℕ := 2 * v + (B v).toNat

theorem mark_strictMono (B : ℕ → Bool) : StrictMono (mark B) := by
  intro u v huv
  unfold mark
  cases B u <;> cases B v <;> simp [Bool.toNat] <;> omega

theorem doubled_tally_half (total v : ℕ) (small : v < 2) :
    (2 * total + v) / 2 = total := by
  omega

theorem mark_prefix (B : ℕ → Bool) (total : ℕ) :
    mark B total - 2 * total = (B total).toNat := by
  unfold mark
  omega

theorem mark_suffix (B : ℕ → Bool) (total v : ℕ) (small : v < 2) :
    mark (fun w => B (w / 2)) (2 * total + v) - 4 * total =
      2 * v + (B total).toNat := by
  change 2 * (2 * total + v) + (B ((2 * total + v) / 2)).toNat - 4 * total =
    2 * v + (B total).toNat
  rw [doubled_tally_half total v small]
  omega

theorem undo_step (scale head remaining extra : ℕ) :
    scale * (head + remaining) + extra - scale * head =
      scale * remaining + extra := by
  rw [Nat.mul_add]
  omega

theorem undo_all (scale extra : ℕ) (digits : List ℕ) :
    digits.foldl (fun v digit => v - scale * digit)
      (scale * digits.sum + extra) = extra := by
  induction digits with
  | nil => simp
  | cons head rest ih =>
      rw [List.sum_cons, List.foldl_cons, undo_step, ih]

def advance {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (advance f k x)

theorem advance_add {α : Type*} (f : α → α) (j k : ℕ) (x : α) :
    advance f (j + k) x = advance f k (advance f j x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact congrArg f ih

theorem closed_advance {α : Type*} (f : α → α) (cut : ℕ → α → Prop)
    {horizon layer steps : ℕ} {x : α}
    (closed : ∀ j < horizon, ∀ s, cut j s → cut (j + 1) (f s))
    (bounded : layer + steps ≤ horizon) (member : cut layer x) :
    cut (layer + steps) (advance f steps x) := by
  induction steps with
  | zero => exact member
  | succ k ih =>
      have earlier := ih (by omega)
      simpa only [Nat.add_succ, advance] using
        (closed (layer + k) (by omega) _ earlier)

theorem safeAndForced {α : Type*} (f : α → α) (encode : ℕ → ℕ → α)
    (b : Bool) (half : ℕ) (taboo : α → Prop) (cut : ℕ → α → Prop)
    (prefixPath : advance f half (encode 0 0) = encode half b.toNat)
    (suffixPath : ∀ v < 2, advance f half (encode half v) =
      encode (half + half) (2 * v + b.toNat))
    (tabooCode : ∀ v, taboo (encode (half + half) v) ↔ v = 2)
    (starts : cut 0 (encode 0 0))
    (closed : ∀ j < half + half, ∀ s, cut j s → cut (j + 1) (f s))
    (avoids : ∀ s, cut (half + half) s → ¬taboo s) :
    ¬taboo (advance f (half + half) (encode 0 0)) ∧
      (cut half (encode half 1) ↔ b = true) := by
  have small : b.toNat < 2 := by cases b <;> decide
  constructor
  · rw [advance_add, prefixPath, suffixPath _ small, tabooCode]
    cases b <;> decide
  · cases b with
    | false =>
        have suffixFalse : advance f half (encode half 1) =
            encode (half + half) 2 := suffixPath 1 (by decide)
        constructor
        · intro member
          have reached := closed_advance f cut closed (Nat.le_refl (half + half)) member
          rw [suffixFalse] at reached
          exact (avoids _ reached ((tabooCode 2).mpr rfl)).elim
        · intro impossible
          contradiction
    | true =>
        constructor
        · intro _
          rfl
        · intro _
          have reached := closed_advance f cut closed
            (show 0 + half ≤ half + half by omega) starts
          rw [Nat.zero_add, prefixPath] at reached
          exact reached

end PEqualNP.Research.SymmetricCutReadout

#print axioms PEqualNP.Research.SymmetricCutReadout.mark_strictMono
#print axioms PEqualNP.Research.SymmetricCutReadout.doubled_tally_half
#print axioms PEqualNP.Research.SymmetricCutReadout.mark_prefix
#print axioms PEqualNP.Research.SymmetricCutReadout.mark_suffix
#print axioms PEqualNP.Research.SymmetricCutReadout.undo_step
#print axioms PEqualNP.Research.SymmetricCutReadout.undo_all
#print axioms PEqualNP.Research.SymmetricCutReadout.advance_add
#print axioms PEqualNP.Research.SymmetricCutReadout.closed_advance
#print axioms PEqualNP.Research.SymmetricCutReadout.safeAndForced
