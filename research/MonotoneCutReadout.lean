import ParityCutQueryTree

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

namespace CutTranscript

/-- Answer true only at the positive marks. -/
noncomputable def lowerOracle (tr : CutTranscript n) (X : CutWord n) : Bool := by
  classical
  exact decide ((X,true) ∈ tr)

/-- Answer false only at the negative marks. -/
noncomputable def upperOracle (tr : CutTranscript n) (X : CutWord n) : Bool := by
  classical
  exact decide ((X,false) ∉ tr)

theorem reads_lowerOracle {tr : CutTranscript n} {c : CutWord n → Bool}
    (reads : tr.Reads c) : tr.Reads tr.lowerOracle := by
  classical
  intro X b hit
  cases b
  · have mark : (X,true) ∉ tr := by
      intro other
      exact Bool.noConfusion ((reads X false hit).symm.trans (reads X true other))
    simp [lowerOracle,mark]
  · simp [lowerOracle,hit]

theorem reads_upperOracle {tr : CutTranscript n} {c : CutWord n → Bool}
    (reads : tr.Reads c) : tr.Reads tr.upperOracle := by
  classical
  intro X b hit
  cases b
  · simp [upperOracle,hit]
  · have mark : (X,false) ∉ tr := by
      intro other
      exact Bool.noConfusion ((reads X true hit).symm.trans (reads X false other))
    simp [upperOracle,mark]

theorem lowerOracle_le_cut {f c : CutWord n → Bool} (valid : CriticalCut f c)
    (tr : CutTranscript n)
    (paths : ∀ X, (X,true) ∈ tr → ParityReach f (fun _ => false) X) :
    tr.lowerOracle ≤ c := by
  classical
  intro X
  apply Bool.le_iff_imp.mpr
  intro yes
  have marked : (X,true) ∈ tr := by simpa [lowerOracle] using yes
  exact valid.true_of_parity_prefix (paths X marked)

theorem cut_le_upperOracle {f c : CutWord n → Bool} (valid : CriticalCut f c)
    (tr : CutTranscript n)
    (paths : ∀ X, (X,false) ∈ tr → ParityReach f X (fun _ => true)) :
    c ≤ tr.upperOracle := by
  classical
  intro X
  apply Bool.le_iff_imp.mpr
  intro yes
  have unmarked : (X,false) ∉ tr := by
    intro marked
    exact Bool.noConfusion (yes.symm.trans (valid.false_of_parity_suffix (paths X marked)))
  simp [upperOracle,unmarked]

end CutTranscript

namespace CutQueryTree

/-- For a readout monotone on all Boolean oracles, one transcript and
the paths for its true answers certify a forced true outcome. -/
theorem monotone_forced_true_iff (T : CutQueryTree n) (f : CutWord n → Bool)
    (clear : ¬ ParityReach f (fun _ => false) (fun _ => true))
    (monotone : Monotone T.eval) :
    (∀ c, CriticalCut f c → T.eval c = true) ↔
      ∃ tr ∈ T.transcripts true, tr.Reads tr.lowerOracle ∧
        ∀ X, (X,true) ∈ tr → ParityReach f (fun _ => false) X := by
  constructor
  · intro forced
    have value := forced _ (parityReachIndicator_criticalCut f clear)
    obtain ⟨tr,leaf,reads⟩ := (T.eval_eq_iff_reads _ true).mp value
    exact ⟨tr,leaf,CutTranscript.reads_lowerOracle reads,fun X hit =>
      (parityReachIndicator_true_iff f X).mp (reads X true hit)⟩
  · rintro ⟨tr,leaf,reads,paths⟩ c valid
    have value := (T.eval_eq_iff_reads _ true).mpr ⟨tr,leaf,reads⟩
    exact Bool.le_iff_imp.mp (monotone (tr.lowerOracle_le_cut valid paths)) value

/-- The dual certificate uses paths from the observed false answers
to the top vertex. -/
theorem monotone_forced_false_iff (T : CutQueryTree n) (f : CutWord n → Bool)
    (clear : ¬ ParityReach f (fun _ => false) (fun _ => true))
    (monotone : Monotone T.eval) :
    (∀ c, CriticalCut f c → T.eval c = false) ↔
      ∃ tr ∈ T.transcripts false, tr.Reads tr.upperOracle ∧
        ∀ X, (X,false) ∈ tr → ParityReach f X (fun _ => true) := by
  constructor
  · intro forced
    have value := forced _ (cutWithoutSuffix_criticalCut f clear)
    obtain ⟨tr,leaf,reads⟩ := (T.eval_eq_iff_reads _ false).mp value
    exact ⟨tr,leaf,CutTranscript.reads_upperOracle reads,fun X hit =>
      (cutWithoutSuffix_false_iff f X).mp (reads X false hit)⟩
  · rintro ⟨tr,leaf,reads,paths⟩ c valid
    have value := (T.eval_eq_iff_reads _ false).mpr ⟨tr,leaf,reads⟩
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have lifted := Bool.le_iff_imp.mp (monotone (tr.cut_le_upperOracle valid paths)) yes
    exact Bool.noConfusion (value.symm.trans lifted)

end CutQueryTree

end PEqualNP.ResolutionCover.SliceComparator
