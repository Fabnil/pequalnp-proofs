import PoweredColorTransfer

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (RelativeApproximates)

variable {k c : ℕ}

theorem powered_color_family (N : Fin k → Finset (Fin c)) (m r h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c)
    (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u+u^r ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u+(3*r+2)*u^r) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η →
        (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r <
          (1-η)*(collisionPairCount N : ℝ)^r →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget (u^r) C.nonlinearGates.card+2+u+r*u^r := by
  obtain ⟨M⟩ := Power.powered_partite_board (pairs N m) r h kPos mPos hTwo
  have source := list_lower_of_color_separator N m L lower
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced, ?_⟩
  · simpa only [Power.variable_count, card_test] using M.lower
  · simpa only [Power.slot_count, card_test] using M.size
  · intro _ C η nonneg gap approx
    have bound := source _ (powered_color_separator M C η nonneg cPos gap approx)
    simpa only [card_test] using bound

theorem balanced_power_gap (N : Fin (2*c) → Finset (Fin c)) (cPos : 0 < c)
    (somePair : 0 < collisionPairCount N) (few : collisionPairCount N ≤ 64*c)
    (r : ℕ) (η : ℝ) (etaNonneg : 0 ≤ η)
    (powerGap : (1+η)*(63/64 : ℝ)^r < 1-η) :
    (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit (2*c) c))^r <
      (1-η)*(collisionPairCount N : ℝ)^r := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  have deficit : CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
    unfold CliqueValue.colorDeficit
    push_cast
    field_simp [ne_of_gt positive]
    ring
  let I := (collisionPairCount N : ℝ)
  have iPos : 0 < I := by dsimp only [I]; exact_mod_cast somePair
  have small : I ≤ 64*(c : ℝ) := by dsimp only [I]; exact_mod_cast few
  have cap : max 0 (I-(c : ℝ)) ≤ (63/64 : ℝ)*I := by
    exact max_le (by positivity) (by linarith only [small])
  rw [deficit]
  change (1+η)*(max 0 (I-(c : ℝ)))^r < (1-η)*I^r
  calc
    _ ≤ (1+η)*((63/64 : ℝ)*I)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) cap r)
        (by linarith only [etaNonneg])
    _ = ((1+η)*(63/64 : ℝ)^r)*I^r := by rw [mul_pow]; ring
    _ < _ := mul_lt_mul_of_pos_right powerGap (pow_pos iPos _)

/-- The amplification power can be fixed before choosing the list system. -/
theorem uniform_power_gap (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η < 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ (c : ℕ) (N : Fin (2*c) → Finset (Fin c)),
      0 < c → 0 < collisionPairCount N → collisionPairCount N ≤ 64*c →
      (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit (2*c) c))^r <
        (1-η)*(collisionPairCount N : ℝ)^r := by
  obtain ⟨r, positive, gap⟩ := exists_power_relative_gap η etaNonneg etaSmall
  exact ⟨r, positive, fun _ N cPos somePair few => balanced_power_gap N cPos somePair few r η etaNonneg gap⟩

end PEqualNP.SparsePartite.Collision
