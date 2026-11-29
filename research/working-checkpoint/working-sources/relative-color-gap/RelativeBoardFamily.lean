import RelativePartiteColor
import Mathlib.Data.Nat.Sqrt

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (RelativeApproximates)

variable {k c : ℕ}

theorem collision_relative_color_family (N : Fin k → Finset (Fin c)) (m h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η → 2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit k c →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := sparse_partite_marked_board (pairs N m) kPos mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced, ?_⟩
  · simpa only [card_test] using M.lower
  · simpa only [card_test] using M.size
  · intro _ C η etaNonneg gap approx
    have bound := source _ (relative_partite_color_separator M C η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

theorem balanced_list_relative_gap (N : Fin (2*c) → Finset (Fin c)) (cPos : 0 < c)
    (few : collisionPairCount N ≤ 64*c) (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η ≤ 1/200) :
    2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit (2*c) c := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  have deficit : CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
    unfold CliqueValue.colorDeficit
    push_cast
    field_simp [ne_of_gt positive]
    ring
  have pairsCap : (collisionPairCount N : ℝ) ≤ 64*(c : ℝ) := by exact_mod_cast few
  rw [deficit]
  calc
    _ ≤ (2*η)*(64*(c : ℝ)) := mul_le_mul_of_nonneg_left pairsCap (by positivity)
    _ ≤ (2*(1/200 : ℝ))*(64*(c : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left etaSmall (by norm_num)) (by positivity)
    _ < (c : ℝ) := by linarith only [positive]

/-- A concrete relative-error regime with logarithmic incidence girth. -/
theorem balanced_relative_log_girth_family (N : Fin (2*c) → Finset (Fin c)) (m L : ℕ)
    (cLarge : 16 ≤ c) (mPos : 0 < m) (few : collisionPairCount N ≤ 64*c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 158760*(Nat.sqrt c)*c*m^2 ∧
      NoShort (Nat.log 2 c / 2) B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η → η ≤ 1/200 →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  let h := Nat.log 2 c / 2
  let u := collisionPairCount N*m*m
  have cPos : 0 < c := by omega
  have logLarge : 4 ≤ Nat.log 2 c := Nat.le_log_of_pow_le (b := 2) (by decide) cLarge
  have hTwo : 2 ≤ h := by dsimp [h]; omega
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balanced, bound⟩ :=
    collision_relative_color_family N m h L (by omega) mPos hTwo cPos lower
  have switch : 2^h ≤ Nat.sqrt c := by
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have tests : u ≤ 64*c*m*m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right m few)
  have pad : c*m ≤ c*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (c*m) mPos
  have enlarge : c ≤ c*m*m := by
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c mPos : c ≤ c*m).trans pad
  have sameTerms : 11*(2*c)*m+3*(2*c)+8*u = 22*(c*m)+6*c+8*u := by ring
  have sameTests : 64*c*m*m = 64*(c*m*m) := by ring
  have terms : 11*(2*c)*m+3*(2*c)+8*u ≤ 540*(c*m*m) := by
    rw [sameTests] at tests
    rw [sameTerms]
    omega
  have overall : B.card ≤ 158760*(Nat.sqrt c)*c*m^2 := by
    calc
      _ ≤ 294*2^h*(11*(2*c)*m+3*(2*c)+8*u) := size
      _ ≤ (294*(Nat.sqrt c))*(540*(c*m*m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 294 switch) terms
      _ = _ := by ring
  refine ⟨B, q, ?_, overall, girth, degree, sat, qPos, balanced, ?_⟩
  · simpa only [← Nat.mul_assoc] using marks
  · intro s C η etaNonneg etaSmall approx
    exact bound s C η etaNonneg (balanced_list_relative_gap N cPos few η etaNonneg etaSmall) approx

end PEqualNP.SparsePartite.Collision
