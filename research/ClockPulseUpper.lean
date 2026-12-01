import ClockPulseGeometry
import PlainThirdRound
import RankBarrierCompiler
import PerTargetRankOptimal

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

variable {n M g : ℕ} {h : (Fin n → Bool) → Bool}

def clockPulseScore (S : Word n 1 → ℕ) (X : ClockPulseWord n M) : ℕ :=
  clockedScore (c:=2*M-5) S X

theorem clockPulseScore_parity {S : Word n 1 → ℕ}
    (parity : ∀ X, S X % 2 = (target h X).toNat) (X : ClockPulseWord n M) :
    clockPulseScore S X % 2 = (clockPulseTarget h X).toNat := by
  change (1+hammingWeight (clockPulseClock X)+S (clockPulseBase X)) % 2 = _
  have baseParity := parity (clockPulseBase X)
  unfold clockPulseTarget
  by_cases even : hammingWeight (clockPulseClock X) % 2 = 0
  · cases bit : target h (clockPulseBase X) <;>
      simp [even,bit,Bool.toNat] at baseParity ⊢ <;> omega
  · cases bit : target h (clockPulseBase X) <;>
      simp [even,bit,Bool.toNat] at baseParity ⊢ <;> omega

private theorem clockPulseScore_cap {S : Word n 1 → ℕ} {cap : ℕ}
    (range : ∀ Y, S Y ≤ cap) (X : ClockPulseWord n M) :
    clockPulseScore S X ≤ 1+(2*M-5)+cap := by
  change 1+hammingWeight (clockPulseClock X)+S (clockPulseBase X) ≤ _
  have clockCap : hammingWeight (clockPulseClock X) ≤ 2*M-5 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact Nat.add_le_add (Nat.add_le_add_left clockCap 1) (range _)

def clockPulseCheapBudget (n K g : ℕ) : ℕ :=
  tripleRankRoundGateBudget K
    (clockedScoreThresholdBudget (2*(3*K)-5) (scoreThresholdBudget n 1 g))

/-- Each input is misclassified by exactly one of the three small circuits. -/
theorem clockPulse_cheap_third (K t : ℕ) (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (source : Cb (Fin n) g h) :
    ∃ F : Fin 3 → ClockPulseWord n (3*K) → Bool,
      (∀ j, NegationComputes (clockPulseCheapBudget n K g) t (F j)) ∧
      ∀ X, (∑ j, if F j X = clockPulseTarget h X then 0 else (1/3 : ℝ)) = 1/3 := by
  obtain ⟨S,range,parity,thresholds⟩ := exists_cheap_score (q:=1) source
  let score (X : ClockPulseWord n (3*K)) := clockPulseScore S X
  have cap (X : ClockPulseWord n (3*K)) : score X ≤ 6*K := by
    have bound := clockPulseScore_cap range X
    change score X ≤ 1+(2*(3*K)-5)+4*1 at bound
    omega
  refine ⟨plainThirdRound score,fun j => ?_,fun X => ?_⟩
  · exact negation_compiles_plainThirdRound K t limit score cap
      (monotone_compiles_clockedScore S thresholds) j
  · exact plainThirdRound_uniform_error score (clockPulseScore_parity parity) X

def clockPulseExactBudget (n K : ℕ) : ℕ :=
  tripleRankRoundGateBudget K
    (clockedScoreThresholdBudget (2*(3*K)-5) (monotoneTruthTableBudget (3*n+1+4*1)))

/-- Using finite truth tables for monotone tests permits exact agreement at
the all-zero input, with error at most one third everywhere else. -/
theorem clockPulse_exact_bottom_third (K t : ℕ) (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (mono : Monotone h) :
    ∃ F : Fin 3 → ClockPulseWord n (3*K) → Bool,
      (∀ j, NegationComputes (clockPulseExactBudget n K) t (F j)) ∧
      (∀ X, (∑ j, if F j X = clockPulseTarget h X then 0 else (1/3 : ℝ)) ≤ 1/3) ∧
      ∀ j, F j (fun _ => false) = clockPulseTarget (M:=3*K) h (fun _ => false) := by
  let baseScore := dropScore (target (q:=1) h)
  let score (X : ClockPulseWord n (3*K)) := clockPulseScore baseScore X
  have baseCap (X : Word n 1) : baseScore X ≤ 2 := by
    have ordered : X ≤ fun _ => true := fun i => Bool.le_true (X i)
    apply (dropScore_mono (target h) ordered).trans
    simp [dropScore,target_dropCount (q:=1) mono,clockPulse_base_top]
  have cap (X : ClockPulseWord n (3*K)) : score X ≤ 6*K-1 := by
    have bound := clockPulseScore_cap baseCap X
    change score X ≤ 1+(2*(3*K)-5)+2 at bound
    omega
  have parity (X : ClockPulseWord n (3*K)) : score X % 2 = (clockPulseTarget h X).toNat :=
    clockPulseScore_parity (dropScore_parity (target h)) X
  have bottom : clockPulseTarget (M:=3*K) h (fun _ => false) = true := by
    simpa using (clockPulseTarget_A (M:=3*K) (w:=0) h (Nat.zero_le _))
  have odd : score (fun _ => false) % 2 = 1 := by simpa [bottom] using parity (fun _ => false)
  have thresholds (k : ℕ) :
      MonotoneComputes (monotoneTruthTableBudget (3*n+1+4*1))
        (fun X => decide (k ≤ baseScore X)) := by
    apply monotone_compiles_truthTable
    intro X Y ordered
    apply Bool.le_iff_imp.mpr
    simp only [decide_eq_true_eq]
    exact fun passed => passed.trans (dropScore_mono (target h) ordered)
  refine ⟨tripleRankRound score,fun j => ?_,fun X => ?_,fun j => ?_⟩
  · exact negation_compiles_tripleRankRound K t positive limit score cap
      (monotone_compiles_clockedScore baseScore thresholds) j
  · rw [tripleRankRound_uniform_error score parity odd X]
    split_ifs <;> norm_num
  · have correct := tripleRankRound_error_count score parity odd (fun _ => false)
    rw [ite_eq_left rfl,Finset.card_eq_zero] at correct
    by_contra wrong
    have member : j ∈ Finset.univ.filter (fun i : Fin 3 =>
        tripleRankRound score i (fun _ => false) ≠ clockPulseTarget (M:=3*K) h (fun _ => false)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,wrong⟩
    rw [correct] at member
    exact Finset.notMem_empty _ member

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
