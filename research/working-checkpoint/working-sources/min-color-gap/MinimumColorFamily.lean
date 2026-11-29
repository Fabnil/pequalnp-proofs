import MinimumColorTransfer

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (MinimumFactorApproximates)

variable {c : ℕ}

/-- The least integer penalty whose product with the color gap exceeds
the factor slack above the all-positive baseline. -/
def positivePenalty (factor q colors : ℕ) : ℕ :=
  ((factor-1)*q)/colors+1

theorem positive_penalty_gap (factor q colors : ℕ) (factorOne : 1 ≤ factor) (colorsPos : 0 < colors) :
    (factor : ℝ)*(q : ℝ) < (q : ℝ)+(positivePenalty factor q colors : ℝ)*(colors : ℝ) := by
  let slack := (factor-1)*q
  have remainder := Nat.mod_lt slack colorsPos
  have split : (slack/colors)*colors + slack%colors = slack := by
    simpa only [Nat.mul_comm colors] using Nat.div_add_mod slack colors
  have exceeds : slack < positivePenalty factor q colors*colors := by
    change slack < (slack/colors+1)*colors
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have strictReal : ((slack : ℕ) : ℝ) < (positivePenalty factor q colors : ℝ)*(colors : ℝ) := by
    exact_mod_cast exceeds
  dsimp only [slack] at strictReal
  rw [Nat.cast_mul, Nat.cast_sub factorOne, Nat.cast_one] at strictReal
  nlinarith only [strictReal]

theorem positive_penalty_le_shore (factor q colors : ℕ) (within : factor ≤ colors)
    (qPos : 0 < q) (colorsPos : 0 < colors) : positivePenalty factor q colors ≤ q := by
  have strict : factor-1 < colors := by omega
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul colorsPos).mpr
  rw [Nat.mul_comm q colors]
  exact Nat.mul_lt_mul_of_pos_right strict qPos

theorem balanced_color_deficit (cPos : 0 < c) :
    CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  unfold CliqueValue.colorDeficit
  push_cast
  field_simp [ne_of_gt positive]
  ring

/-- One fixed board handles all minimum approximation factors. The positive
two-level alphabet varies with the requested factor and the shore size. -/
theorem balanced_minimum_color_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*m+6*c+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ q ≤ B.card ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (factor : ℝ),
        MinimumFactorApproximates B (fun w => AffineMonotone.eval C w C.output) 0 1 factor →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) ∧
      (∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (factor : ℕ), 1 ≤ factor →
        MinimumFactorApproximates B (fun w => AffineMonotone.eval C w C.output)
          1 (positivePenalty factor q c : ℝ) (factor : ℝ) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨M⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  have deficit := balanced_color_deficit cPos
  have shore : M.q ≤ M.board.card := by rw [← M.balanced 0]; exact Finset.card_image_le
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, shore, M.balanced, ?_, ?_⟩
  · simpa only [card_test, ← Nat.mul_assoc] using M.lower
  · simpa only [card_test, ← Nat.mul_assoc] using M.size
  · intro _ C factor approx
    have gap : factor*(0*(M.q : ℝ)) < 0*(M.q : ℝ)+1*CliqueValue.colorDeficit (2*c) c := by
      simpa [deficit] using (show (0 : ℝ) < c by exact_mod_cast cPos)
    have result := source _ (minimum_color_separator M C 0 1 factor (by norm_num) cPos gap approx)
    simpa only [card_test] using result
  · intro _ C factor factorOne approx
    let scale := (positivePenalty factor M.q c : ℝ)
    have gap : (factor : ℝ)*(1*(M.q : ℝ)) < 1*(M.q : ℝ)+scale*CliqueValue.colorDeficit (2*c) c := by
      simpa only [scale, one_mul, deficit] using positive_penalty_gap factor M.q c factorOne cPos
    have result := source _ (minimum_color_separator M C 1 scale (factor : ℝ)
      (by dsimp only [scale]; positivity) cPos gap approx)
    simpa only [card_test] using result

end PEqualNP.SparsePartite.Collision
