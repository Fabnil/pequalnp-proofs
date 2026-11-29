import PoweredColorFamily

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- A one-sided maximization factor gives the corresponding two-sided
relative guarantee. -/
theorem factor_implies_relative (B : Finset Triple) (F : (↥B → ℝ) → ℝ)
    (R : ℝ) (factor : 1 ≤ R)
    (approx : ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
      (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ R*F w) ∧
      ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)) :
    RelativeApproximates B F (1-1/R) := by
  have rPos : 0 < R := by linarith only [factor]
  have small : 1/R ≤ 1 := (div_le_iff₀ rPos).mpr (by simpa only [one_mul] using factor)
  intro w binaryWeights
  obtain ⟨lower, b, valid, upper⟩ := approx w binaryWeights
  constructor
  · intro f covers
    calc
      _ = weightedScore w (point f)/R := by ring
      _ ≤ F w := (div_le_iff₀ rPos).mpr (by simpa only [mul_comm] using lower f covers)
  · have zero : 0 ≤ weightedScore w (point b) := by
      unfold weightedScore
      apply Finset.sum_nonneg
      intro t _
      have wNonneg : 0 ≤ w t := (binaryWeights t).elim (fun e => by simp [e]) (fun e => by simp [e])
      exact mul_nonneg wNonneg (by unfold point; positivity)
    refine ⟨b, valid, upper.trans ?_⟩
    calc
      weightedScore w (point b) = 1*weightedScore w (point b) := by rw [one_mul]
      _ ≤ (1+(1-1/R))*weightedScore w (point b) :=
        mul_le_mul_of_nonneg_right (by linarith only [small]) zero

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

/-- An explicit logarithmic power for an integer approximation factor. -/
theorem integer_factor_power_gap (c : ℕ) (cLarge : 2 ≤ c) :
    let r := 64*(Nat.log 2 c+2)
    let η := (1 : ℝ)-1/(c : ℝ)
    0 ≤ η ∧ η < 1 ∧ (1+η)*(63/64 : ℝ)^r < 1-η := by
  let p := Nat.log 2 c+2
  let η := (1 : ℝ)-1/(c : ℝ)
  have cReal : (2 : ℝ) ≤ c := by exact_mod_cast cLarge
  have cPos : (0 : ℝ) < c := by linarith only [cReal]
  have frac : 1/(c : ℝ) ≤ 1 := (div_le_iff₀ cPos).mpr (by linarith only [cReal])
  have fracPos : 0 < 1/(c : ℝ) := by positivity
  have good : 0 ≤ η := sub_nonneg.mpr frac
  have small : η < 1 := by dsimp only [η]; linarith only [fracPos]
  have block : (63/64 : ℝ)^64 ≤ (1/2 : ℝ) := by norm_num
  have estimate : (63/64 : ℝ)^(64*p) ≤ (1/2 : ℝ)^p := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) block p
  have width : 2*c < 2^p := by
    have lc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    calc
      2*c < 2*2^(Nat.log 2 c+1) := Nat.mul_lt_mul_of_pos_left lc (by decide)
      _ = 2^p := (Nat.mul_comm 2 _).trans (pow_succ 2 (Nat.log 2 c+1)).symm
  have widthReal : 2*(c : ℝ) < (2 : ℝ)^p := by exact_mod_cast width
  have tiny : (1/2 : ℝ)^p < 1/(2*(c : ℝ)) := by
    rw [div_pow, one_pow]
    exact one_div_lt_one_div_of_lt (by positivity) widthReal
  refine ⟨good,small,?_⟩
  change (1+η)*(63/64 : ℝ)^(64*p) < 1-η
  calc
    _ ≤ (1+η)*(1/2 : ℝ)^p := mul_le_mul_of_nonneg_left estimate (by linarith only [good])
    _ ≤ 2*(1/2 : ℝ)^p := mul_le_mul_of_nonneg_right (by linarith only [small]) (by positivity)
    _ < 2*(1/(2*(c : ℝ))) := mul_lt_mul_of_pos_left tiny (by norm_num)
    _ = 1-η := by
      dsimp only [η]
      field_simp [ne_of_gt cPos]
      ring

end PEqualNP.SparsePartite.Collision
