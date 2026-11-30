import CriticalRankCut
import NearFischerCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n M r g h : ℕ}
variable {f c : (Fin n → Bool) → Bool}

/-- At threshold `2*j`, only the two weights next to the boundary can
depend on the function or the cut. -/
theorem criticalRankOfCut_threshold_iff {j : ℕ} (positive : 0 < j) (X : Fin n → Bool) :
    j ≤ criticalRankOfCut f c X ↔
      2*j+1 ≤ hammingWeight X ∨
        (2*j ≤ hammingWeight X ∧ (f X = false ∨ c X = true)) ∨
        (2*j-1 ≤ hammingWeight X ∧ f X = false ∧ c X = true) := by
  obtain ⟨lowBound, highBound⟩ := criticalScoreOfCut_bounds f c X
  rw [criticalRankOfCut, Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))]
  by_cases high : 2*j+1 ≤ hammingWeight X
  · have pass : j*2 ≤ criticalScoreOfCut f c X := by omega
    simp [high, pass]
  · by_cases middle : hammingWeight X = 2*j
    · have even : hammingWeight X % 2 = 0 := by omega
      have atMiddle : 2*j ≤ hammingWeight X := by omega
      have atLow : 2*j-1 ≤ hammingWeight X := by omega
      cases fx : f X <;> cases cx : c X <;>
        simp [criticalScoreOfCut, OnParity, even, fx, cx, high, atMiddle, atLow] <;> omega
    · by_cases low : hammingWeight X = 2*j-1
      · have odd : hammingWeight X % 2 ≠ 0 := by omega
        have belowMiddle : ¬ 2*j ≤ hammingWeight X := by omega
        have atLow : 2*j-1 ≤ hammingWeight X := by omega
        cases fx : f X <;> cases cx : c X <;>
          simp [criticalScoreOfCut, OnParity, odd, fx, cx, high, belowMiddle, atLow] <;> omega
      · have belowMiddle : ¬ 2*j ≤ hammingWeight X := by omega
        have belowLow : ¬ 2*j-1 ≤ hammingWeight X := by omega
        have fails : ¬ j*2 ≤ criticalScoreOfCut f c X := by omega
        simp [high, belowMiddle, belowLow, fails]

def criticalCutThresholdBudget (n g h : ℕ) : ℕ :=
  3*hammingWeightThresholdBudget n + 2*g + 2*h + 8

theorem cb_criticalRankOfCut_threshold (source : Cb (Fin n) g f)
    (classifier : Cb (Fin n) h c) (j : ℕ) :
    Cb (Fin n) (criticalCutThresholdBudget n g h)
      (fun X => decide (j ≤ criticalRankOfCut f c X)) := by
  by_cases zero : j = 0
  · subst j
    apply Cb.congr ((Cb.const true).mono (by unfold criticalCutThresholdBudget; omega))
    intro X
    simp
  · have high := cb_hammingWeight_threshold n (2*j+1)
    have middle := cb_hammingWeight_threshold n (2*j)
    have low := cb_hammingWeight_threshold n (2*j-1)
    have built := high.or
      ((middle.and (source.not.or classifier)).or (low.and (source.not.and classifier)))
    apply Cb.congr (built.mono (by unfold criticalCutThresholdBudget; omega))
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact (criticalRankOfCut_threshold_iff (Nat.pos_of_ne_zero zero) X).symm

/-- A small ordinary circuit for a valid cut supplies the rank tests needed
for compilation at the critical number of negations. -/
theorem negation_compiles_of_criticalCut (shape : n+1 = 2*M) (limit : M ≤ 2^r)
    (bottom : f (fun _ => false) = true) (cut : CriticalCut f c)
    (source : Cb (Fin n) g f) (classifier : Cb (Fin n) h c) :
    NegationComputes
      (saturatedNegationGateBudget n M g (criticalCutThresholdBudget n g h)) r f := by
  exact negation_compiles_with_bounded_rank (criticalRankOfCut f c) bottom
    (criticalRankOfCut_mono f c cut) (by
      intro X Y order one zero
      exact criticalRankOfCut_lt_of_drop f c cut order one zero)
    (criticalRankOfCut_le_nearFischerRank f c cut bottom) (criticalRankOfCut_lt f c cut shape)
    (by omega) (by omega) limit source (fun j => cb_criticalRankOfCut_threshold source classifier j.val)

end PEqualNP.ResolutionCover.SliceComparator
