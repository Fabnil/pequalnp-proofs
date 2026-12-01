import ExactClockLower
import ExactClockUpper
import ExactClockFeasibility

namespace PEqualNP.ResolutionCover.SliceComparator.ExactClock

open PEqualNP.Outside.L_lib_823 (Cb)

abbrev dataWidth (t : ℕ) : ℕ := 2*(2^t-1)-2
abbrev clockWidth (t : ℕ) : ℕ := 4*(2^t-1)+1

private theorem width_eq_exact (t : ℕ) : clockWidth t = 2*(2^(t+1)-1)-1 := by
  unfold clockWidth
  rw [pow_succ]
  have positive : 0 < (2:ℕ)^t := by positivity
  omega

theorem critical_clock_arity {t : ℕ} (large : 2 ≤ t) :
    dataWidth t + clockWidth t + 1 = 6*(2^t-1) := by
  have powGe : 4 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large
  unfold dataWidth clockWidth
  omega

def oneMoreNegationBudget (t g : ℕ) : ℕ :=
  criticalScoreNegationBudget (dataWidth t+clockWidth t) (3*(2^t-1))
    (g+4*clockWidth t+6) (calibratedCutBudget (dataWidth t) g)

/-- The same target has a polynomial calibrated triple, supports exact
computation within t+1 NOTs, and forces every exact circuit at that
budget to pay the monotone complexity of the data predicate. One more
NOT gives an explicit polynomial ordinary gate bound. -/
theorem exact_vs_calibrated_on_critical_clock {t g : ℕ} (large : 2 ≤ t)
    {h : (Fin (dataWidth t) → Bool) → Bool} (bottom : h (fun _ => false) = false)
    (top : h (fun _ => true) = true) (mono : Monotone h) (source : Cb (Fin (dataWidth t)) g h) :
    let f := target (L:=clockWidth t) h
    PromisedThirdTriple (fun _ => True) f
      (calibratedTripleBudget (dataWidth t) (clockWidth t) (2^t-1) g) t ∧
    (∃ s, NegationComputes s (t+1) f) ∧
    (∀ s, NegationComputes s (t+1) f → MonotoneComputes (s+(t+1)) h) ∧
    NegationComputes (oneMoreNegationBudget t g) (t+2) f := by
  dsimp only
  have powGe : 4 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large
  refine ⟨target_has_calibrated_triple_at_budget (by omega) (by omega) bottom top mono source, ?_, ?_, ?_⟩
  · rw [width_eq_exact t]
    exact exact_clock_feasible (r:=t+1) (by omega) mono source
  · intro s compiled
    rw [width_eq_exact t] at compiled
    exact monotone_of_exact_clock bottom compiled
  · have dataPos : 0 < dataWidth t := by unfold dataWidth; omega
    have dataEven : dataWidth t % 2 = 0 := by unfold dataWidth; omega
    have shape : dataWidth t+clockWidth t+1 = 2*(3*(2^t-1)) := by rw [critical_clock_arity large]; omega
    have limit : 3*(2^t-1) ≤ 2^(t+2) := by rw [pow_add]; norm_num; omega
    exact negation_compiles_of_criticalCut_width_one shape limit
      (calibratedCut_valid dataPos dataEven bottom top mono) (cb_target source)
      (cb_calibratedCut bottom source)

end PEqualNP.ResolutionCover.SliceComparator.ExactClock
