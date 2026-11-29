import SharedPolicyDistance
import PolicyPacking
import PermutationBall
import AssignmentPowerBound
import Mathlib.Data.Fintype.Perm

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {n r s : ℕ}

theorem binary_assignment_packing (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (S : Finset (BlockPermutation n r))
    (separated : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → 4 * ε < (disagreementCount P Q : ℝ)) :
    S.card ≤ 2 ^ C.nonlinearGates.card := by
  apply policy_packing C maxOnly S permutationMask
  intro P memP Q memQ ne p hitP hitQ
  exact (not_lt_of_ge (shared_policy_disagreement C maxOnly ε approx P Q p hitP hitQ))
    (separated P memP Q memQ ne)

private abbrev oneBlock (P : Equiv.Perm (Fin n)) : BlockPermutation n 1 := fun _ => P

private theorem disagreement_one (P Q : Equiv.Perm (Fin n)) :
    disagreementCount (oneBlock P) (oneBlock Q) = permutationDistance P Q := by
  simp [disagreementCount, permutationDistance]

/-- An unconditional counting bound on the maxima of any circuit uniformly
approximating the binary assignment optimum. -/
theorem binary_assignment_factorial_bound (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (d : ℕ) (error : 4 * ε ≤ (d : ℝ)) :
    n.factorial ≤ 2 ^ C.nonlinearGates.card * (2 ^ n * (n + 1) ^ d) := by
  classical
  have cover := policy_cover_count C maxOnly (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun P => permutationMask (oneBlock P)) (fun P Q => permutationDistance P Q ≤ d)
    (2 ^ n * (n + 1) ^ d) (fun P _ => permutation_ball_card_le P d) (by
      intro P _ Q _ p hitP hitQ
      have close := shared_policy_disagreement C maxOnly ε approx (oneBlock P) (oneBlock Q) p hitP hitQ
      rw [disagreement_one] at close
      exact Nat.cast_le.mp (close.trans error))
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using cover

/-- At side length `4 * 2^k`, additive error at most one eighth of the side
length requires at least `(k - 10) * 2^k` maximum gates. -/
theorem binary_assignment_power_max_lower (k : ℕ) (C : Circuit (Input (4 * 2 ^ k) 1) s)
    (maxOnly : MaxOnly C) (ε : ℝ) (error : ε ≤ ((4 * 2 ^ k : ℕ) : ℝ) / 8)
    (approx : Approximates (4 * 2 ^ k) 1 (fun w => eval C w C.output) ε) :
    (k - 10) * 2 ^ k ≤ C.nonlinearGates.card := by
  apply power_assignment_budget k C.nonlinearGates.card
  refine binary_assignment_factorial_bound C maxOnly ε approx (2 * 2 ^ k) ?_
  push_cast at error ⊢
  linarith

end PEqualNP.ResolutionCover.Assignment
