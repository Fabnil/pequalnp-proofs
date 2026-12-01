import BasePulseScoreCircuit
import EndpointBudgetTransfer
import OverlapClockRounding

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

variable {n K t g : ℕ} {h : (Fin n → Bool) → Bool}

/-- The clock may count any prescribed set of raw input bits of the
base pulse. -/
def overlapPulseTarget (C : Finset (Fin (3*n+5))) (h : (Fin n → Bool) → Bool)
    (X : Fin (3*n+5) → Bool) : Bool :=
  xor (decide (overlapClockWeight C X % 2 = 0)) (target (q:=1) h X)

theorem overlapClockTarget_of_basePulse (C : Finset (Fin (3*n+5))) :
    overlapClockTarget C (dropScore (target (q:=1) h)) = overlapPulseTarget C h := by
  funext X
  have base := dropScore_parity (target (q:=1) h) X
  have parity : overlapClockScore C (dropScore (target (q:=1) h)) X % 2 =
      (overlapPulseTarget C h X).toNat := by
    unfold overlapClockScore overlapPulseTarget
    by_cases even : overlapClockWeight C X % 2 = 0 <;> cases bit : target (q:=1) h X <;>
      simp [even,bit,Bool.toNat] at base ⊢ <;> omega
  unfold overlapClockTarget
  rw [parity]
  cases overlapPulseTarget C h X <;> decide

/-- Overlaying the clock on all but four raw coordinates admits small
triples, including perfect accuracy at zero. -/
theorem overlapPulse_triple_approximation (C : Finset (Fin (3*n+5))) (shape : (3*n+5)+1 = 6*K)
    (clockCard : C.card = 6*K-5) (limit : K+1 ≤ 2^t)
    (mono : Monotone h) (source : Cb (Fin n) g h) :
    ∃ F : Fin 3 → (Fin (3*n+5) → Bool) → Bool,
      (∀ j, NegationComputes (overlapClockTripleBudget (3*n+5) K (basePulseThresholdBudget n g)) t (F j)) ∧
      (∀ X, endpointError (overlapPulseTarget C h) F (fun _ => (1/3 : ℝ)) X ≤ 1/3) ∧
      endpointError (overlapPulseTarget C h) F (fun _ => (1/3 : ℝ)) (fun _ => false) = 0 := by
  let S := dropScore (target (q:=1) h)
  have cap (X : Fin (3*n+5) → Bool) : S X ≤ 2 := by
    have bound := dropScore_mono (target (q:=1) h) (show X ≤ (fun _ => true) from fun _ => Bool.le_true _)
    have atTop : S (fun _ => true) = 2 := by
      simp [S,dropScore,target_dropCount (q:=1) mono,clockPulse_base_top]
    exact bound.trans atTop.le
  have zero : S (fun _ => false) = 0 := by
    have none : ¬ ∃ Y : Word n 1, Y ≤ (fun _ => false) ∧ target h Y = true := by
      rintro ⟨Y,le,hit⟩
      have small : Y = fun _ => false := le_antisymm le (fun _ => Bool.false_le _)
      rw [small,clockPulse_base_zero] at hit
      contradiction
    have notReady := mt ((exists_base_pulse_iff mono (fun _ => false)).mpr) none
    simp [S,dropScore_eq_base_pulse mono,clockPulse_base_zero,notReady]
  obtain ⟨F,built,error,perfect⟩ := overlapClock_triple_approximation C S shape clockCard limit
    (dropScore_mono _) cap zero (cb_basePulseScore_threshold source mono)
  have equals : overlapClockTarget C S = overlapPulseTarget C h := overlapClockTarget_of_basePulse C
  rw [equals] at error perfect
  exact ⟨F,built,error,perfect⟩

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
