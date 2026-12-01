import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped Fin.NatCast

variable {q : ℕ} [NeZero q] {α : Type*}

/-- Advance the clock and move the state from its old prefix permutation
to the next. The update is reversible at every clock value. -/
def clockedStep (frames : Fin q → Equiv.Perm α) : Equiv.Perm (Fin q × α) where
  toFun p := (p.1 + 1, frames (p.1 + 1) ((frames p.1).symm p.2))
  invFun p := (p.1 - 1, frames (p.1 - 1) ((frames p.1).symm p.2))
  left_inv p := by simp
  right_inv p := by simp

theorem clockedStep_apply_of_schedule (frames gates : Fin q → Equiv.Perm α)
    (fits : ∀ i, (frames i).trans (gates i) = frames (i + 1))
    (i : Fin q) (x : α) : clockedStep frames (i, x) = (i + 1, gates i x) := by
  change (i + 1, frames (i + 1) ((frames i).symm x)) = _
  rw [← fits i]
  simp

theorem iterate_clockedStep_apply (frames : Fin q → Equiv.Perm α) (k : ℕ)
    (i : Fin q) (x : α) :
    (clockedStep frames)^[k] (i, x) =
      (i + (k : Fin q), frames (i + (k : Fin q)) ((frames i).symm x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc]
    simp [clockedStep]

/-- A full turn restores every state, including arbitrary auxiliary bits
and every possible initial clock value. -/
theorem clockedStep_period (frames : Fin q → Equiv.Perm α) :
    (clockedStep frames)^[q] = id := by
  funext p
  rcases p with ⟨i, x⟩
  simp [iterate_clockedStep_apply]

theorem clockedStep_checkpoint (frames : Fin q → Equiv.Perm α)
    (init : frames 0 = Equiv.refl α) (k : ℕ) (x : α) :
    (clockedStep frames)^[k] (0, x) = ((k : Fin q), frames (k : Fin q) x) := by
  simp [iterate_clockedStep_apply, init]

end PEqualNP.ResolutionCover.SliceComparator
