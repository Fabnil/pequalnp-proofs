import PromiseCriticalPair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m p r h : ℕ}

/-- Retain the positive witnesses on data where the separator says true. -/
def maskedPositive (V : PairVerifier m) (d : (Fin m → Bool) → Bool) : PairVerifier m :=
  fun z u => V z u && d z

/-- Retain the negative witnesses on data where the separator says false. -/
def maskedNegative (W : PairVerifier m) (d : (Fin m → Bool) → Bool) : PairVerifier m :=
  fun z v => W z v && !d z

private theorem checkVerifier_agrees_at (right : Bool) (X : Fin (6*m+p) → Bool)
    {V W : PairVerifier m}
    (same : V (decodeData X) (decodeWitness right X) = W (decodeData X) (decodeWitness right X)) :
    checkVerifier V right X = checkVerifier W right X := by
  simp only [checkVerifier,same]

/-- Masking gives a valid completion exactly when all conflict-free data are separated. -/
theorem checkpoint_completion_mask_iff (p : ℕ) (V W : PairVerifier m) (d : (Fin m → Bool) → Bool)
    (positive : 0 < m) :
    CheckpointCompletion p V W (pairParity p (maskedPositive V d) (maskedNegative W d)) ↔
      SeparatesConflictFree V W d := by
  constructor
  · intro valid
    constructor
    · intro z u free accepted
      let X := lowerWord p z u
      have datum : decodeData X = z := by
        funext i
        simp [X,decodeData,lowerWord]
      have agree := valid X (Or.inr (datum.symm ▸ free))
      have parity : OnParity (pairParity p V W) X := by
        apply (onParity_pairParity_iff p V W X).mpr
        refine ⟨fun _ => by simpa [X] using accepted, ?_, ?_⟩
        · simp [X]
        · simp [X,show 2*m ≠ 4*m by omega]
      have kept : OnParity (pairParity p (maskedPositive V d) (maskedNegative W d)) X :=
        agree.trans parity
      have pass := ((onParity_pairParity_iff p (maskedPositive V d) (maskedNegative W d) X).mp kept).1
        (lowerWord_weight p z u)
      have maskPass : maskedPositive V d z u = true := by simpa [X] using pass
      simp only [maskedPositive,Bool.and_eq_true] at maskPass
      exact maskPass.2
    · intro z v free accepted
      let X := upperWord p z v
      have datum : decodeData X = z := by
        funext i
        simp [X,decodeData,upperWord]
      have agree := valid X (Or.inr (datum.symm ▸ free))
      have parity : OnParity (pairParity p V W) X := by
        apply (onParity_pairParity_iff p V W X).mpr
        refine ⟨?_, ?_, fun _ => by simpa [X] using accepted⟩
        · simp [X,show 4*m ≠ 2*m by omega]
        · simp [X]
      have kept : OnParity (pairParity p (maskedPositive V d) (maskedNegative W d)) X :=
        agree.trans parity
      have pass := ((onParity_pairParity_iff p (maskedPositive V d) (maskedNegative W d) X).mp kept).2.2
        (upperWord_weight p z v)
      have maskPass : maskedNegative W d z v = true := by simpa [X] using pass
      simp only [maskedNegative,Bool.and_eq_true,Bool.not_eq_true'] at maskPass
      exact maskPass.2
  · intro separated
    rintro X (⟨lower,upper⟩ | free)
    · simp [pairParity,twoCheckpointParity,lower,upper]
    · have lower : maskedPositive V d (decodeData X) (decodeWitness false X) =
          V (decodeData X) (decodeWitness false X) := by
        cases accepted : V (decodeData X) (decodeWitness false X)
        · simp [maskedPositive,accepted]
        · simp [maskedPositive,accepted,separated.1 _ _ free accepted]
      have upper : maskedNegative W d (decodeData X) (decodeWitness true X) =
          W (decodeData X) (decodeWitness true X) := by
        cases accepted : W (decodeData X) (decodeWitness true X)
        · simp [maskedNegative,accepted]
        · simp [maskedNegative,accepted,separated.2 _ _ free accepted]
      simp only [pairParity,twoCheckpointParity,checkVerifier_agrees_at false X lower,
        checkVerifier_agrees_at true X upper]

/-- For an always-accepting positive verifier, the constant-false mask is valid
exactly when every datum admits a negative witness. -/
theorem universalCheckpoint_completion_iff (p : ℕ) (W : PairVerifier m) (positive : 0 < m) :
    CheckpointCompletion p (fun _ _ => true) W (pairParity p (fun _ _ => false) W) ↔
      ∀ z, ∃ w, W z w = true := by
  classical
  have left : maskedPositive (fun _ _ => true : PairVerifier m) (fun _ => false) =
      fun _ _ => false := by
    funext z u
    rfl
  have right : maskedNegative W (fun _ => false) = W := by
    funext z w
    simp [maskedNegative]
  have mask := checkpoint_completion_mask_iff p (fun _ _ => true) W (fun _ => false) positive
  rw [left,right] at mask
  refine mask.trans ⟨?_,?_⟩
  · intro separated z
    by_contra absent
    have free : ConflictFree (fun _ _ => true) W z := fun both => absent both.2
    cases separated.1 z (fun _ => false) free rfl
  · intro everywhere
    refine ⟨?_,fun _ _ _ _ => rfl⟩
    intro z u free accepted
    exact (free ⟨⟨u,accepted⟩,everywhere z⟩).elim

/-- Both verifier gates in the candidate can be fixed to false independently of `W`. -/
theorem fixedUniversalCheckpoint_completion_iff (p : ℕ) (W : PairVerifier m) (positive : 0 < m) :
    CheckpointCompletion p (fun _ _ => true) W
      (pairParity p (fun _ _ => false) (fun _ _ => false)) ↔
      ∀ z, ∃ w, W z w = true := by
  have same (X : Fin (6*m+p) → Bool) (promised : CheckpointPromise p (fun _ _ => true) W X) :
      pairParity p (fun _ _ => false) (fun _ _ => false) X = pairParity p (fun _ _ => false) W X := by
    rcases promised with ⟨_,outsideUpper⟩ | free
    · simp [pairParity,twoCheckpointParity,outsideUpper]
    · have noWitness : checkVerifier W true X = false := by
        apply Bool.eq_false_of_not_eq_true
        intro accepted
        have checked := ((checkVerifier_true_iff W true X).mp accepted).2.2
        exact free ⟨⟨fun _ => false,rfl⟩,⟨decodeWitness true X,checked⟩⟩
      have never : checkVerifier (fun _ _ => false) true X = false := by simp [checkVerifier]
      simp only [pairParity,twoCheckpointParity,noWitness,never]
  refine Iff.trans ?_ (universalCheckpoint_completion_iff p W positive)
  exact ⟨fun valid X promised => (same X promised).symm.trans (valid X promised),
    fun valid X promised => (same X promised).trans (valid X promised)⟩

private theorem pairParity_poly_critical_of_separator {g h k : ℕ} {V W : PairVerifier m}
    (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (separated : Separates V W d) (small : Cb (Fin m) k d) :
    NegationComputes (pairParityPolynomialBound (6*m+p) g h k) r (pairParity p V W) := by
  obtain ⟨C,fit,nots,correct⟩ := pairParity_negation_compiles_of_separator
    positive shape left right separated small
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans
    (pairParityNegationBudget_le_polynomial shape)⟩,nots,correct⟩

/-- The candidate has a small critical-budget circuit on every instance. -/
theorem universalCheckpoint_candidate_critical (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) {W : PairVerifier m} (right : VerifierCircuit h W) :
    NegationComputes (pairParityPolynomialBound (6*m+p) 1 h 1) r
      (pairParity p (fun _ _ => false) W) := by
  have separated : Separates (fun _ _ => false) W (fun _ => false) :=
    ⟨by simp,fun _ _ _ => rfl⟩
  exact pairParity_poly_critical_of_separator positive shape (Cb.const false) right separated (Cb.const false)

theorem fixedUniversalCheckpoint_candidate_critical (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r) :
    NegationComputes (pairParityPolynomialBound (6*m+p) 1 1 1) r
      (pairParity (m := m) p (fun _ _ => false) (fun _ _ => false)) :=
  universalCheckpoint_candidate_critical positive shape (Cb.const false)

/-- The same promise also has an always-valid small completion with a constant-true choice. -/
theorem universalCheckpoint_fallback (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (W : PairVerifier m) :
    CheckpointCompletion p (fun _ _ => true) W (pairParity p (fun _ _ => true) (fun _ _ => false)) ∧
      NegationComputes (pairParityPolynomialBound (6*m+p) 1 1 1) r
        (pairParity (m := m) p (fun _ _ => true) (fun _ _ => false)) := by
  have separated : SeparatesConflictFree (fun _ _ => true) W (fun _ => true) := by
    refine ⟨fun _ _ _ _ => rfl,?_⟩
    intro z w free accepted
    exact (free ⟨⟨fun _ => false,rfl⟩,⟨w,accepted⟩⟩).elim
  have left : maskedPositive (fun _ _ => true : PairVerifier m) (fun _ => true) =
      fun _ _ => true := by
    funext z u
    rfl
  have right : maskedNegative W (fun _ => true) = fun _ _ => false := by
    funext z w
    simp [maskedNegative]
  have valid := (checkpoint_completion_mask_iff p (fun _ _ => true) W (fun _ => true) positive).mpr separated
  rw [left,right] at valid
  refine ⟨valid,?_⟩
  have sep : Separates (fun _ _ => true : PairVerifier m) (fun _ _ => false) (fun _ => true) :=
    ⟨fun _ _ _ => rfl,by simp⟩
  exact pairParity_poly_critical_of_separator positive shape (Cb.const true) (Cb.const false) sep (Cb.const true)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
