import ClockPulseRank

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {n M K w t : ℕ} {I : Type*} [Fintype I]
variable {h : (Fin n → Bool) → Bool}
variable {F : I → ClockPulseWord n M → Bool} {R : I → ClockPulseWord n M → ℕ} {mass : I → ℝ}

/-- The rank intervals at consecutive odd clock levels are joined
sample by sample. The intervening even pulse proves their order,
and the calibrated means force equality at the join. -/
theorem clockPulse_join_odd (prof : ThirdRankProfile (clockPulseTarget h) F R mass K)
    (shape : M = 3*K) (large : 3 ≤ M) (positive : 0 < w) (odd : w%2=1) (within : w+2 ≤ 2*M-5)
    {C : Word n 1} (pulse : target h C = true) {j : I} (live : 0 < mass j) :
    R j (clockPulseB n M w) = R j (clockPulseA n M (w+2)) := by
  have evenNext : (w+1)%2=0 := by omega
  have oddNext : (w+2)%2≠0 := by omega
  have ordered (i : I) (hi : 0 < mass i) : R i (clockPulseB n M w) ≤ R i (clockPulseA n M (w+2)) := by
    have evenAt := ((clockPulse_saturation prof shape large (w:=w+1) (by omega) (by omega) pulse).2 i hi).1
    have oddAt := ((clockPulse_saturation prof shape large (w:=w+2) (by omega) within pulse).2 i hi).1
    rw [ite_eq_left evenNext] at evenAt
    rw [ite_eq_right oddNext] at oddAt
    calc
      _ ≤ R i (clockPulseB n M (w+1)) := prof.mono i (clockPulseB_mono n M (by omega))
      _ = R i (clockPulseAt M (w+1) C) := evenAt.symm
      _ ≤ R i (clockPulseAt M (w+2) C) := prof.mono i (clockPulseAt_mono M C (by omega))
      _ = _ := oddAt
  have eqBefore := (clockPulse_mean_anchors prof shape large positive (by omega) pulse).2
  have eqAfter := (clockPulse_mean_anchors prof shape large (w:=w+2) (by omega) within pulse).1
  have nextCount : clockPulsePairCount (w+2) = clockPulsePairCount w+1 := by
    unfold clockPulsePairCount
    omega
  have equal : meanRank R mass (clockPulseB n M w) = meanRank R mass (clockPulseA n M (w+2)) := by
    rw [eqBefore,eqAfter,nextCount,Nat.cast_add,Nat.cast_one]
    ring
  exact CriticalPair.rank_agrees_on_live_sample mass prof.nonneg ordered equal live

/-- The initial clock edge uses at most one unit of rank. The last
anchor uses all K units. With K above one, every live sample crosses
at least one intervening odd block. -/
theorem clockPulse_each_live_crosses (prof : ThirdRankProfile (clockPulseTarget h) F R mass K)
    (shape : M = 3*K) (room : 1 < K) {j : I} (live : 0 < mass j) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 2*M-5 ∧ w%2=1 ∧
      R j (clockPulseA n M w) < R j (clockPulseB n M w) := by
  classical
  have large : 3 ≤ M := by omega
  obtain ⟨C,pulse⟩ := exists_clockPulsePoint h
  have firstMean : meanRank R mass (clockPulseA n M 1) = 2/3 := by
    simpa [clockPulsePairCount,one_add_one_eq_two] using
      (clockPulse_mean_anchors prof shape large (w:=1) (by decide) (by omega) pulse).1
  let bottom : ClockPulseWord n M := fun _ => false
  have bottomValue : clockPulseTarget h bottom = true := by
    rw [show bottom = clockPulseA n M 0 from (clockPulseA_zero n M).symm]
    simpa using clockPulseTarget_A h (M:=M) (w:=0) (by omega)
  have atOneValue : clockPulseTarget h (clockPulseA n M 1) = false := by
    simpa using clockPulseTarget_A h (M:=M) (w:=1) (by omega)
  have firstOrder : bottom ≤ clockPulseA n M 1 := fun _ => Bool.false_le _
  have atClockOne := prof.mean_gap_of_bottom_drops (q:=1) (by decide) (clockPulseA n M 1)
    (fun _ => bottom) (fun _ => clockPulseA n M 1) (fun _ => firstOrder) (fun _ => le_rfl)
    (by intro a b before; have eq : a=b := Subsingleton.elim _ _; subst b; exact (lt_irrefl _ before).elim)
    (fun _ => bottomValue) (fun _ => atOneValue) (fun _ _ => rfl)
  have zeroMean : meanRank R mass bottom = 0 := by
    have low := prof.mean_nonneg bottom
    norm_num at atClockOne
    linarith
  have startZero : R j bottom = 0 := by
    have same : (∑ i, mass i*(R i bottom : ℝ)) = ∑ i, mass i*((0 : ℕ) : ℝ) := by
      change meanRank R mass bottom = _
      simp [zeroMean]
    exact (CriticalPair.rank_agrees_on_live_sample mass prof.nonneg (fun i _ => Nat.zero_le (R i bottom))
      same.symm live).symm
  have width : meanRank R mass (clockPulseA n M 1)-meanRank R mass bottom ≤ 1-(0:ℝ)-1/3 := by
    rw [firstMean,zeroMean]
    norm_num
  have firstSat := prof.saturation_of_drop le_rfl firstOrder le_rfl bottomValue atOneValue
    prof.perfect.le (prof.error _) width
  have start : R j (clockPulseA n M 1) ≤ 1 := by
    simpa only [startZero,Nat.zero_add] using (firstSat.2 j live).2.2
  let L := 2*M-5
  have lastCount : clockPulsePairCount L + 2 = M := by unfold L clockPulsePairCount; omega
  have lastReal : (clockPulsePairCount L : ℝ)+2 = (M : ℝ) := by exact_mod_cast lastCount
  have endMean : meanRank R mass (fun _ => true) = (K : ℝ) := by
    have value := (clockPulse_mean_anchors prof shape large (w:=L) (by dsimp [L]; omega) le_rfl pulse).2
    change meanRank R mass (clockPulseB n M (2*M-5)) = _ at value
    rw [clockPulseB_top,lastReal] at value
    have realShape : (M : ℝ) = 3*(K : ℝ) := by exact_mod_cast shape
    linarith
  have endRank : R j (fun _ => true) = K := by
    have same : (∑ i, mass i*(R i (fun _ => true) : ℝ)) = ∑ i, mass i*(K : ℝ) := by
      change meanRank R mass (fun _ => true) = _
      rw [endMean,← Finset.sum_mul,prof.total,one_mul]
    exact CriticalPair.rank_agrees_on_live_sample mass prof.nonneg
      (fun i _ => prof.cap i (fun _ => true)) same live
  by_contra absent
  have flat (k : ℕ) (pos : 0 < k) (within : k ≤ 2*M-5) (odd : k%2=1) :
      R j (clockPulseB n M k) = R j (clockPulseA n M k) :=
    le_antisymm (le_of_not_gt (fun rise => absent ⟨k,pos,within,odd,rise⟩))
      (prof.mono j (clockPulseA_le_at (fun _ => true)))
  have allAt (i : ℕ) (within : 2*i+1 ≤ 2*M-5) :
      R j (clockPulseB n M (2*i+1)) = R j (clockPulseA n M 1) := by
    induction i with
    | zero => exact flat 1 (by decide) within (by decide)
    | succ i ih =>
      have room' : (2*i+1)+2 ≤ 2*M-5 := by omega
      have here := clockPulse_join_odd prof shape large (w:=2*i+1) (by omega) (by omega) room' pulse live
      have grow : 2*(i+1)+1 = (2*i+1)+2 := by omega
      have matchNext := flat (2*(i+1)+1) (by omega) (by omega) (by omega)
      rw [grow,← here] at matchNext
      rw [show 2*(i+1)+1=(2*i+1)+2 from grow]
      exact matchNext.trans (ih (by omega))
  have last := allAt (M-3) (by omega)
  rw [show 2*(M-3)+1=2*M-5 by omega,clockPulseB_top,endRank] at last
  omega

/-- Every positive-weight circuit in the calibrated profile computes
the source function through a monotone gate-list projection with
only its own size and NOT budget. -/
theorem clockPulse_each_sample_monotone (shape : M = 3*(2^t-1)) (nontrivial : 2 ≤ t)
    (D : I → Circuit) (size : I → ℕ)
    (fit : ∀ j, Admissible ((3*n+1+4*1)+(2*M-5)) (size j) (D j))
    (limit : ∀ j, notCount (D j) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, endpointError (clockPulseTarget (M:=M) h) (fun j X => (D j).eval (input X)) mass X ≤ 1/3)
    (perfect : endpointError (clockPulseTarget (M:=M) h) (fun j X => (D j).eval (input X)) mass
      (fun _ => false) = 0) :
    ∀ j, 0 < mass j → MonotoneComputes (size j+t) h := by
  let R j := notTranscriptRank ((3*n+1+4*1)+(2*M-5)) (D j)
  have cap (j : I) (X : ClockPulseWord n M) : R j X ≤ 2^t-1 := by
    have up := (notTranscriptRank_lt (D j) X).trans_le (Nat.pow_le_pow_right (by decide) (limit j))
    change R j X < 2^t at up
    omega
  let prof : ThirdRankProfile (clockPulseTarget h) (fun j X => (D j).eval (input X)) R mass (2^t-1) :=
    ⟨nonneg,total,fun j => (notTranscriptRank_order (D j) (fit j)).1,
      fun j => (notTranscriptRank_order (D j) (fit j)).2,cap,error,perfect⟩
  have power : 2^2 ≤ (2 : ℕ)^t := Nat.pow_le_pow_right (by decide) nontrivial
  have room : 1 < 2^t-1 := by omega
  intro j live
  obtain ⟨level,positive,within,_,rise⟩ := clockPulse_each_live_crosses prof shape room live
  obtain ⟨C,pulse⟩ := exists_clockPulsePoint h
  let i := R j (clockPulseA n M level)
  have test := (rank_tests (D j) (fit j) i).1.mono (Nat.add_le_add_left (limit j) _)
  apply (test.rankProbe (clockPulsePivotSource n M level)).congr
  intro z
  rw [clockPulsePivot_eq_probe]
  simpa only [rankThreshold,Nat.lt_iff_add_one_le,R,i] using
    clockPulse_probe_of_rise prof shape (by omega) positive within pulse live rise z

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
