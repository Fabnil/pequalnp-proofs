import AssignmentColumnCover
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Log

namespace PEqualNP.ResolutionCover.Saturation

open Assignment (Input Approximates)
open AffineMonotone (MaxOnly eval)

/-- If at least a `1/b` fraction of the masks hit the baseline, each block
of `b` independent shifts cuts the union-bound failure estimate by at least half. -/
theorem density_cover_budget {N A b : ℕ} (positive : 0 < N) (size : A ≤ N)
    (density : N ≤ b*A) :
    N * (N-A)^(b*(Nat.log 2 N+1)) < N^(b*(Nat.log 2 N+1)) := by
  let D := N-A
  have split : D + A = N := Nat.sub_add_cancel size
  have d_le : D ≤ N := Nat.sub_le _ _
  have half : 2*D^b ≤ N^b := by
    cases b with
    | zero => simp at density; omega
    | succ b =>
      have mul : D^b*D ≤ b.succ*D^b*A := by
        calc
          D^b*D ≤ D^b*(b.succ*A) := Nat.mul_le_mul_left _ (d_le.trans density)
          _ = b.succ*D^b*A := by ac_rfl
      calc
        2*D^b.succ = D^b.succ + D^b.succ := by rw [two_mul]
        _ ≤ D^b.succ + b.succ*D^b*A := Nat.add_le_add_left (by simpa only [pow_succ] using mul) _
        _ ≤ N^b.succ := by
          simpa only [Nat.cast_id, Nat.succ_sub_one, split] using
            pow_add_mul_le_add_pow (a := D) (b := A) (Nat.zero_le _) (Nat.zero_le _) b.succ
  let H := Nat.log 2 N+1
  have width : N < 2^H := Nat.lt_pow_succ_log_self (by decide) N
  have wider : 2^H * (D^b)^H ≤ (N^b)^H := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left half H
  change N * D^(b*H) < N^(b*H)
  rw [pow_mul, pow_mul]
  by_cases zero : (D^b)^H = 0
  · rw [zero, Nat.mul_zero]
    exact pow_pos (pow_pos positive _) _
  · exact (Nat.mul_lt_mul_of_pos_right width (Nat.pos_of_ne_zero zero)).trans_le wider

private theorem permSaturators_card_le (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) :
    (permSaturators n F).card ≤ n.factorial := by
  simpa only [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ (permSaturators n F)

/-- An inverse-polynomial fraction of saturating masks adds a polynomial
factor to the size of the Boolean separator. -/
theorem dense_saturation_approx_assignment_lower_bound {n s : ℕ} (q L b : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (density : n.factorial ≤ b*(permSaturators n (fun w => eval C w C.output)).card)
    (lower : AssignmentLower n q L) :
    let k := b*(Nat.log 2 n.factorial+1)
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) :=
  partial_saturation_approx_assignment_lower_bound q L _ C maxOnly ε gap approx
    (density_cover_budget (Nat.factorial_pos n) (permSaturators_card_le _ _) density) lower

/-- A quantitative bound on the number of saturating permutation masks.
It also applies if the set is empty. -/
theorem saturation_density_tradeoff {n s : ℕ} (q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (lower : AssignmentLower n q L) :
    (permSaturators n (fun w => eval C w C.output)).card * L ≤
      2*n.factorial*(Nat.log 2 n.factorial+1) *
        (ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card+1) := by
  let N := n.factorial
  let A := (permSaturators n (fun w => eval C w C.output)).card
  let H := Nat.log 2 N+1
  let B := ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card
  change A*L ≤ 2*N*H*(B+1)
  by_cases none : A = 0
  · simp only [none, Nat.zero_mul, Nat.zero_le]
  let b := N/A+1
  have total : A ≤ N := permSaturators_card_le _ _
  have density : N ≤ b*A ∧ b*A ≤ 2*N := by
    dsimp only [b]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/A) A]
    have split := Nat.div_add_mod N A
    have small := Nat.mod_lt N (Nat.pos_of_ne_zero none)
    omega
  have cost : L ≤ (b*H)*B + (b*H-1) :=
    dense_saturation_approx_assignment_lower_bound q L b C maxOnly ε gap approx density.1 lower
  have relaxed : L ≤ (b*H)*(B+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact cost.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
  calc
    A*L ≤ A*((b*H)*(B+1)) := Nat.mul_le_mul_left _ relaxed
    _ = (b*A)*H*(B+1) := by ac_rfl
    _ ≤ 2*N*H*(B+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ density.2)

end PEqualNP.ResolutionCover.Saturation
