import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator

open Function

/-- Every order-preserving update on a finite chain has stationary powers.
This applies to arbitrary products because monotone functions compose. -/
theorem ordered_iterate_saturates {r : ℕ} (f : Fin r → Fin r) (order : Monotone f) :
    f^[r] = f^[r + 1] := by
  funext x
  let orbit (i : ℕ) := f^[i] x
  change orbit r = orbit (r + 1)
  by_contra moving
  have step (i : ℕ) : orbit (i + 1) = f (orbit i) :=
    Function.iterate_succ_apply' f i x
  have distinct (i : ℕ) (hi : i ≤ r) : orbit i ≠ orbit (i + 1) := by
    intro equal
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have later := congrArg (f^[j]) equal
    change f^[j] (f^[i] x) = f^[j] (f^[i + 1] x) at later
    have index : j + i = r := by omega
    have nextIndex : j + (i + 1) = r + 1 := by omega
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, index, nextIndex] at later
    exact moving later
  rcases le_total (orbit 0) (orbit 1) with up | down
  · have ascending (i : ℕ) : orbit i ≤ orbit (i + 1) := by
      induction i with
      | zero => exact up
      | succ i ih =>
        simpa only [step] using order ih
    have bound (i : ℕ) (hi : i ≤ r) : i ≤ (orbit i).val := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have rise := lt_of_le_of_ne (ascending i) (distinct i (by omega))
        have riseValue : (orbit i).val < (orbit (i + 1)).val := rise
        have previous := ih (by omega)
        omega
    exact (Nat.not_le_of_lt (orbit r).isLt) (bound r le_rfl)
  · have descending (i : ℕ) : orbit (i + 1) ≤ orbit i := by
      induction i with
      | zero => exact down
      | succ i ih =>
        simpa only [step] using order ih
    have bound (i : ℕ) (hi : i ≤ r) : i + (orbit i).val ≤ (orbit 0).val := by
      induction i with
      | zero => simp
      | succ i ih =>
        have fall := lt_of_le_of_ne (descending i) (Ne.symm (distinct i (by omega)))
        have fallValue : (orbit (i + 1)).val < (orbit i).val := fall
        have previous := ih (by omega)
        omega
    have total := bound r le_rfl
    have below := (orbit 0).isLt
    omega

end PEqualNP.ResolutionCover.SliceComparator
