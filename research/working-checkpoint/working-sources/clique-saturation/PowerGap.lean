import CliqueColorTransfer

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)

def powerCliqueSize (t : ℕ) (tTwo : 2 ≤ t) : Fin (t^28+1) :=
  ⟨t^23, Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) (by decide))⟩

theorem power_clique_error_gap (t : ℕ) (tTwo : 2 ≤ t) (ε : ℝ) (error : 16*ε ≤ (t : ℝ)^42) :
    2*ε < colorDeficit (powerCliqueSize t tTwo).val (t^4) := by
  have tReal : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tTwo
  have tPos : (0 : ℝ) < t := by linarith
  change 2*ε < ((((t^23 : ℕ) : ℝ)^2 / ((t^4 : ℕ) : ℝ)) - ((t^23 : ℕ) : ℝ)) / 2
  push_cast
  have ratio : ((t : ℝ)^23)^2 / (t : ℝ)^4 = (t : ℝ)^42 := by
    rw [div_eq_iff (ne_of_gt (pow_pos tPos 4))]
    ring
  rw [ratio]
  have grow : (t : ℝ) ≤ (t : ℝ)^19 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (show 1 ≤ 19 by decide)
  have scale : 2*(t : ℝ)^23 ≤ (t : ℝ)^42 := by
    calc
      _ ≤ (t : ℝ)^19*(t : ℝ)^23 := mul_le_mul_of_nonneg_right (tReal.trans grow) (by positivity)
      _ = _ := by rw [← pow_add]
  have positive : (0 : ℝ) < (t : ℝ)^42 := pow_pos tPos _
  linarith only [scale, positive, error]

/-- An explicit polynomial parameter family whose fixed-girth boards of
quadratic size tolerate a `3/4` power of their triple count as additive error. -/
theorem power_clique_degree_three_family (t h L : ℕ) (tTwo : 2 ≤ t) (hTwo : 2 ≤ h)
    (lower : RealLower (powerCliqueSize t tTwo) (t^4) L) :
    ∃ (B : Finset Triple) (q : ℕ),
      (t^28).choose 2 ≤ B.card ∧ B.card ≤ 5880*2^h*(t^28+1)^2 ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ), 16*ε ≤ (t : ℝ)^42 →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget ((t^28).choose 2) C.nonlinearGates.card+1 := by
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balance, bound⟩ :=
    clique_color_degree_three_family (powerCliqueSize t tTwo) h (t^4) L hTwo
      (Nat.pow_pos (by omega)) lower
  exact ⟨B, q, marks, size, girth, degree, sat, qPos, balance, fun s C ε error approx =>
    bound s C ε (power_clique_error_gap t tTwo ε error) approx⟩

end PEqualNP.ResolutionCover.CliqueValue
