import CriticalCutCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n M r g h : ℕ}
variable {f c : (Fin n → Bool) → Bool}

theorem rankThreshold_criticalRankOfCut_eq_score (i : ℕ) (X : Fin n → Bool) :
    rankThreshold (criticalRankOfCut f c) i X =
      decide (2*(i+1) ≤ criticalScoreOfCut f c X) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rankThreshold, decide_eq_true_eq]
  unfold criticalRankOfCut
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ)), Nat.mul_comm (i+1) 2]

theorem rankGuard_criticalRankOfCut_eq_score (cut : CriticalCut f c) (i : ℕ)
    (X : Fin n → Bool) :
    rankGuard (criticalRankOfCut f c) f i X =
      decide (2*i+1 ≤ criticalScoreOfCut f c X) := by
  let score := criticalScoreOfCut f c X
  have parity : score % 2 = (f X).toNat := criticalScoreOfCut_parity f c cut X
  have digits := Nat.mod_add_div score 2
  have arithmetic :
      (i+1 ≤ score/2 ∨ (i ≤ score/2 ∧ f X = true)) ↔ 2*i+1 ≤ score := by
    cases bit : f X <;> simp [bit, Bool.toNat] at parity ⊢ <;> omega
  apply Bool.eq_iff_iff.mpr
  simp only [rankGuard, rankThreshold, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact arithmetic

private def weightPolarity (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) : Bool :=
  if t % 2 = 0 then !f X else f X

private theorem criticalScore_threshold_iff {t : ℕ} (positive : 0 < t) (X : Fin n → Bool) :
    t ≤ criticalScoreOfCut f c X ↔
      t+1 ≤ hammingWeight X ∨
        (t ≤ hammingWeight X ∧ (weightPolarity f t X = true ∨ c X = true)) ∨
        (t-1 ≤ hammingWeight X ∧ weightPolarity f t X = true ∧ c X = true) := by
  obtain ⟨lower, upper⟩ := criticalScoreOfCut_bounds f c X
  by_cases high : t+1 ≤ hammingWeight X
  · have yes : t ≤ criticalScoreOfCut f c X := by omega
    simp [high, yes]
  · by_cases atMiddle : hammingWeight X = t
    · have notNext : ¬ t+1 ≤ t := by omega
      have low : t-1 ≤ t := by omega
      by_cases even : t % 2 = 0 <;> cases fx : f X <;> cases cx : c X <;>
        simp [criticalScoreOfCut, OnParity, weightPolarity, atMiddle, notNext, low, even, fx, cx] <;>
        omega
    · by_cases atLower : hammingWeight X = t-1
      · have previous : (t-1) % 2 = 0 ↔ t % 2 ≠ 0 := by omega
        have below : ¬ t ≤ t-1 := by omega
        have noNext : ¬ t+1 ≤ t-1 := by omega
        by_cases even : t % 2 = 0 <;> cases fx : f X <;> cases cx : c X <;>
          simp [criticalScoreOfCut, OnParity, weightPolarity, atLower,
            previous, below, noNext, even, fx, cx] <;> omega
      · have below : ¬ t ≤ hammingWeight X := by omega
        have belowLow : ¬ t-1 ≤ hammingWeight X := by omega
        have fails : ¬ t ≤ criticalScoreOfCut f c X := by omega
        simp [high, below, belowLow, fails]

/-- The score threshold varies only between the two weights next to its boundary. -/
theorem criticalScore_threshold_band {t : ℕ} (positive : 0 < t) :
    (fun X => decide (t ≤ criticalScoreOfCut f c X)) =
      bandExtension (t-1) 1 (fun X => decide (t ≤ criticalScoreOfCut f c X)) := by
  funext X
  obtain ⟨lower, upper⟩ := criticalScoreOfCut_bounds f c X
  by_cases low : hammingWeight X < t-1
  · have no : ¬ t ≤ criticalScoreOfCut f c X := by omega
    simp [bandExtension, low, no]
  · by_cases within : hammingWeight X ≤ t-1+1
    · simp [bandExtension, low, within]
    · have yes : t ≤ criticalScoreOfCut f c X := by omega
      simp [bandExtension, low, within, yes]

theorem cb_criticalScore_threshold (source : Cb (Fin n) g f)
    (classifier : Cb (Fin n) h c) (t : ℕ) :
    Cb (Fin n) (criticalCutThresholdBudget n g h)
      (fun X => decide (t ≤ criticalScoreOfCut f c X)) := by
  by_cases zero : t = 0
  · subst t
    apply Cb.congr ((Cb.const true).mono (by unfold criticalCutThresholdBudget; omega))
    simp
  · have signed : Cb (Fin n) (g+1) (weightPolarity f t) := by
      by_cases even : t % 2 = 0
      · exact (Cb.not source).congr (fun X => by simp [weightPolarity, even])
      · exact (source.mono (Nat.le_succ _)).congr (fun X => by simp [weightPolarity, even])
    have high := cb_hammingWeight_threshold n (t+1)
    have middle := cb_hammingWeight_threshold n t
    have low := cb_hammingWeight_threshold n (t-1)
    have built := high.or
      ((middle.and (signed.or classifier)).or (low.and (signed.and classifier)))
    apply Cb.congr (built.mono (by unfold criticalCutThresholdBudget; omega))
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact (criticalScore_threshold_iff (Nat.pos_of_ne_zero zero) X).symm

theorem monotone_criticalScore_threshold (cut : CriticalCut f c) {t : ℕ}
    (positive : 0 < t) (source : Cb (Fin n) g f) (classifier : Cb (Fin n) h c) :
    MonotoneComputes (bandGateBudget n 1 (criticalCutThresholdBudget n g h))
      (fun X => decide (t ≤ criticalScoreOfCut f c X)) := by
  apply monotone_compiles_padded_band (cb_criticalScore_threshold source classifier t)
    (fun X Y order => ?_) (criticalScore_threshold_band positive)
  apply Bool.le_iff_imp.mpr
  simp only [decide_eq_true_eq]
  exact fun yes => yes.trans (criticalScoreOfCut_mono f c cut order)

def criticalScoreNegationBudget (n M g h : ℕ) : ℕ :=
  let band := bandGateBudget n 1 (criticalCutThresholdBudget n g h)
  (M-1)*band+M*band+4*(M-1)+2*M

/-- Compile the even and odd score thresholds directly on width-one bands. -/
theorem negation_compiles_of_criticalCut_width_one (shape : n+1 = 2*M) (limit : M ≤ 2^r)
    (cut : CriticalCut f c) (source : Cb (Fin n) g f) (classifier : Cb (Fin n) h c) :
    NegationComputes (criticalScoreNegationBudget n M g h) r f := by
  apply negation_compiles_rank_guards (criticalRankOfCut f c) f (by omega)
    (criticalRankOfCut_lt f c cut shape) limit
  · intro i
    exact (monotone_criticalScore_threshold cut (t := 2*(i.val+1)) (by omega)
      source classifier).congr (fun X => (rankThreshold_criticalRankOfCut_eq_score i.val X).symm)
  · intro i
    exact (monotone_criticalScore_threshold cut (t := 2*i.val+1) (by omega)
      source classifier).congr (fun X => (rankGuard_criticalRankOfCut_eq_score cut i.val X).symm)

def criticalScorePolynomialBound {R : Type*} [Semiring R] (n g h : R) : R :=
  n*(n+1)*((n+2)^3+36*(n+1)^2+12*(n+1)+4*g+4*h+28)+3*n

theorem criticalScoreNegationBudget_le_polynomial (shape : n+1 = 2*M) :
    criticalScoreNegationBudget n M g h ≤ criticalScorePolynomialBound n g h := by
  have count : (M-1)+M = n := by omega
  have wiring : 4*(M-1)+2*M ≤ 3*n := by omega
  let band := bandGateBudget n 1 (criticalCutThresholdBudget n g h)
  change (M-1)*band + M*band + 4*(M-1)+2*M ≤ _
  rw [← Nat.add_mul, count]
  calc
    _ ≤ n*band+3*n := by omega
    _ = _ := by
      unfold band criticalScorePolynomialBound bandGateBudget criticalCutThresholdBudget hammingWeightThresholdBudget
      ring

end PEqualNP.ResolutionCover.SliceComparator
