import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs

namespace PEqualNP.Outside.L_meta_60329_aux

theorem square_le (K u v : Nat) (hu : u ≤ K) (hv : v ≤ K) :
    min u (K - u) + min v (K - v) ≤ min u v + min (K - u) (K - v) := by
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem square_eq_iff (K u v : Nat) (hu : u ≤ K) (hv : v ≤ K) :
    min u (K - u) + min v (K - v) = min u v + min (K - u) (K - v) ↔
      (2 * u ≤ K ∧ K ≤ 2 * v) ∨ (2 * v ≤ K ∧ K ≤ 2 * u) := by
  simp only [Nat.min_def]
  split_ifs <;> omega

end PEqualNP.Outside.L_meta_60329_aux
