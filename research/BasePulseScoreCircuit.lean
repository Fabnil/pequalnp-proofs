import BasePulseScore
import RankBarrierCompiler
import PaddedCircuitBridge

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n g : ℕ} {h : (Fin n → Bool) → Bool}

private theorem cb_data_source (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) g (fun X => h (data (q:=1) X)) :=
  Cmp.sel (dataCoord n 1) source

private theorem cb_right_complement_source (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) (n+g) (fun X => h (fun j => !rightRail (q:=1) X j)) := by
  have rails := Cmp.ofBits (fun j : Fin n => (Cb.var (rightRailCoord n 1 j)).not)
  simpa only [Fintype.card_fin,Nat.zero_add,Nat.mul_one,rightRail] using Cb.comp rails source

private theorem cb_leftPulseReady (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) (2*n+g+6) (fun X => decide (leftPulseReady h X)) := by
  have control := Cb.bigOr (fun i : Fin (2*1) => Cb.var (leftControlCoord n 1 i))
  have coverage := Cb.bigAnd (fun i : Fin n =>
    (Cb.var (dataCoord n 1 i)).or (Cb.var (leftRailCoord n 1 i)))
  have checks := (control.and coverage).and (cb_data_source source)
  refine (checks.mono (by simp only [Fintype.card_fin]; omega)).congr ?_
  intro X
  apply Bool.eq_iff_iff.mpr
  simp [leftPulseReady,leftControl,leftRail,data,Bool.and_eq_true,Bool.or_eq_true,and_assoc]

private theorem cb_rightPulseReady (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) (4*n+g+10) (fun X => decide (rightPulseReady h X)) := by
  have picked := Cb.var (sideCoord n 1)
  have left := Cb.bigAnd (fun i : Fin n => Cb.var (leftRailCoord n 1 i))
  have control := Cb.bigOr (fun i : Fin (2*1) => Cb.var (rightControlCoord n 1 i))
  have coverage := Cb.bigAnd (fun i : Fin n =>
    (Cb.var (dataCoord n 1 i)).or (Cb.var (rightRailCoord n 1 i)))
  have rejected := (cb_right_complement_source source).not
  have checks := (((picked.and left).and control).and coverage).and rejected
  refine (checks.mono (by simp only [Fintype.card_fin]; omega)).congr ?_
  intro X
  apply Bool.eq_iff_iff.mpr
  simp [rightPulseReady,side,rightControl,leftRail,rightRail,data,
    Bool.and_eq_true,Bool.or_eq_true,and_assoc]

private theorem cb_basePulseReady (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) (6*n+2*g+17) (fun X => decide (leftPulseReady h X ∨ rightPulseReady h X)) := by
  have either := (cb_leftPulseReady source).or (cb_rightPulseReady source)
  refine (either.mono (by omega)).congr ?_
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]

private theorem cb_base_target (source : Cb (Fin n) g h) :
    Cb (Fin (3*n+5)) (300*n+120*g+811) (target (q:=1) h) := by
  have compiled := cb_of_negationComputes (negation_compiles_target (q:=1) (r:=1) source (by decide))
  apply compiled.mono
  unfold scoreGateBudget scoreThresholdBudget
  change 2*(2*(3*(2*(5*n+2*g+10+2)+2))+3*(3*(2*(5*n+2*g+10+2)+2))+8+6)+3 ≤ _
  omega

def basePulseThresholdBudget (n g : ℕ) : ℕ := 306*n+122*g+830

/-- Every level test for the canonical one-drop score has a Boolean circuit
of size linear in the base input count and source circuit size. -/
theorem cb_basePulseScore_threshold (source : Cb (Fin n) g h) (mono : Monotone h) (k : ℕ) :
    Cb (Fin (3*n+5)) (basePulseThresholdBudget n g)
      (fun X => decide (k ≤ dropScore (target (q:=1) h) X)) := by
  match k with
  | 0 =>
    refine ((Cb.const (ι := Fin (3*n+5)) true).mono (by unfold basePulseThresholdBudget; omega)).congr ?_
    intro X
    simp
  | 1 =>
    refine ((cb_basePulseReady source).mono (by unfold basePulseThresholdBudget; omega)).congr ?_
    intro X
    rw [dropScore_eq_base_pulse mono X]
    by_cases hit : target (q:=1) h X = true
    · have reached := (exists_base_pulse_iff mono X).mp ⟨X,le_rfl,hit⟩
      simp [hit,reached]
    · by_cases reached : leftPulseReady h X ∨ rightPulseReady h X <;> simp [hit,reached]
  | 2 =>
    have test := (cb_basePulseReady source).and (cb_base_target source).not
    refine (test.mono (by unfold basePulseThresholdBudget; omega)).congr ?_
    intro X
    rw [dropScore_eq_base_pulse mono X]
    cases target (q:=1) h X <;>
      by_cases reached : leftPulseReady h X ∨ rightPulseReady h X <;> simp [reached]
  | k+3 =>
    refine ((Cb.const (ι := Fin (3*n+5)) false).mono (by unfold basePulseThresholdBudget; omega)).congr ?_
    intro X
    have cap : dropScore (target (q:=1) h) X ≤ 2 := by
      rw [dropScore_eq_base_pulse mono X]
      split_ifs <;> omega
    exact (decide_eq_false (by omega)).symm

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
