import TwoCheckpointParity
import CriticalPairCheck
import CriticalPairInterval
import CriticalPairPivot

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m : ℕ}

def pairParity (p : ℕ) (V W : PairVerifier m) : (Fin (6*m+p) → Bool) → Bool :=
  twoCheckpointParity (2*m) (4*m) (checkVerifier V false)
    (fun X => decide (oneHotAt dataPort X)) (checkVerifier W true)

theorem onParity_pairParity_iff (p : ℕ) (V W : PairVerifier m) (X : Fin (6*m+p) → Bool) :
    OnParity (pairParity p V W) X ↔
      (hammingWeight X = 2*m → checkVerifier V false X = true) ∧
      (2*m < hammingWeight X ∧ hammingWeight X < 4*m → oneHotAt dataPort X) ∧
      (hammingWeight X = 4*m → checkVerifier W true X = true) := by
  unfold pairParity
  simp only [onParity_twoCheckpoint_iff,decide_eq_true_eq]

theorem pairParity_oneHot (p : ℕ) (V W : PairVerifier m) {X : Fin (6*m+p) → Bool}
    (agree : OnParity (pairParity p V W) X) (lower : 2*m ≤ hammingWeight X)
    (upper : hammingWeight X ≤ 4*m) : oneHotAt dataPort X := by
  obtain ⟨lo,mid,hi⟩ := (onParity_pairParity_iff p V W X).mp agree
  by_cases atLower : hammingWeight X = 2*m
  · exact ((checkVerifier_true_iff V false X).mp (lo atLower)).1
  by_cases atUpper : hammingWeight X = 4*m
  · exact ((checkVerifier_true_iff W true X).mp (hi atUpper)).1
  exact mid ⟨by omega,by omega⟩

theorem pairParity_bottom (p : ℕ) (V W : PairVerifier m) (positive : 0 < m) :
    OnParity (pairParity p V W) (fun _ => false) := by
  apply (onParity_pairParity_iff p V W _).mpr
  simp [hammingWeight,show 0 ≠ 2*m by omega,show 0 ≠ 4*m by omega]

theorem pairParity_pivot (p : ℕ) (V W : PairVerifier m) (z : Fin m → Bool) (positive : 0 < m) :
    OnParity (pairParity p V W) (pivotWord p z) := by
  apply (onParity_pairParity_iff p V W _).mpr
  simp [show 3*m ≠ 2*m by omega,show 3*m ≠ 4*m by omega,pivot_data_oneHot]

theorem pairParity_endpoints (p : ℕ) (V W : PairVerifier m) (positive : 0 < m)
    (odd : (6*m+p)%2 = 1) :
    pairParity p V W (fun _ => false) = true ∧ pairParity p V W (fun _ => true) = false :=
  twoCheckpointParity_endpoints (by omega) (by omega) (by omega) odd

abbrev VerifierCircuit (g : ℕ) (V : PairVerifier m) : Prop :=
  Cb (Fin m ⊕ Fin m) g (fun x => V (x ∘ Sum.inl) (x ∘ Sum.inr))

def pairParityGateBudget (m p g h : ℕ) : ℕ :=
  twoCheckpointGateBudget (6*m+p) (g+10*m+2) (5*m+1) (h+10*m+2)

theorem cb_pairParity (p : ℕ) {g h : ℕ} {V W : PairVerifier m}
    (left : VerifierCircuit g V) (right : VerifierCircuit h W) :
    Cb (Fin (6*m+p)) (pairParityGateBudget m p g h) (pairParity p V W) :=
  cb_twoCheckpointParity (cb_checkVerifier left false) (cb_dataOneHot m p)
    (cb_checkVerifier right true) (2*m) (4*m)

/-- A positive witness is exactly a path from the bottom to the input's
middle word. -/
theorem pairParity_prefix_iff (p : ℕ) (V W : PairVerifier m) (z : Fin m → Bool) (positive : 0 < m) :
    ParityReach (pairParity p V W) (fun _ => false) (pivotWord p z) ↔ ∃ u, V z u = true := by
  constructor
  · intro path
    obtain ⟨A,weight,agree,_,tail⟩ := path.exists_at_weight (k := 2*m)
      (by simp [hammingWeight]) (by rw [pivotWord_weight]; omega) (pairParity_bottom p V W positive)
    have accepted := ((onParity_pairParity_iff p V W A).mp agree).1 weight
    have pass := (checkVerifier_true_iff V false A).mp accepted
    have inputEq := (decodeData_eq_of_le tail.le pass.1 (pivot_data_oneHot p z)).trans
      (decodeData_pivot p z)
    exact ⟨decodeWitness false A,by simpa only [inputEq] using pass.2.2⟩
  · rintro ⟨u,accept⟩
    apply twoCheckpointParity_prefix (lower_le_pivot p z u) (lowerWord_weight p z u)
      (by rw [pivotWord_weight]; omega) (by simpa using accept)
    intro Y low high
    simpa only [decide_eq_true_eq] using
      oneHotData_of_between low high (lower_data_oneHot p z u) (pivot_data_oneHot p z)

/-- A negative witness is exactly a path from the input's middle word
to the top. -/
theorem pairParity_suffix_iff (p : ℕ) (V W : PairVerifier m) (z : Fin m → Bool) (positive : 0 < m) :
    ParityReach (pairParity p V W) (pivotWord p z) (fun _ => true) ↔ ∃ v, W z v = true := by
  constructor
  · intro path
    obtain ⟨B,weight,agree,head,_⟩ := path.exists_at_weight (k := 4*m)
      (by rw [pivotWord_weight]; omega) (by simp [hammingWeight]; omega) (pairParity_pivot p V W z positive)
    have accepted := ((onParity_pairParity_iff p V W B).mp agree).2.2 weight
    have pass := (checkVerifier_true_iff W true B).mp accepted
    have inputEq := (decodeData_eq_of_le head.le (pivot_data_oneHot p z) pass.1).symm.trans
      (decodeData_pivot p z)
    exact ⟨decodeWitness true B,by simpa only [inputEq] using pass.2.2⟩
  · rintro ⟨v,accept⟩
    apply twoCheckpointParity_suffix (pivot_le_upper p z v) (upperWord_weight p z v)
      (by rw [pivotWord_weight]; omega) (by simpa using accept)
    intro Y low high
    simpa only [decide_eq_true_eq] using
      oneHotData_of_between low high (pivot_data_oneHot p z) (upper_data_oneHot p z v)

/-- A complete path exists exactly when both verifiers accept the same
data word with some witnesses. -/
theorem pairParity_full_path_iff (p : ℕ) (V W : PairVerifier m) (positive : 0 < m) :
    ParityReach (pairParity p V W) (fun _ => false) (fun _ => true) ↔
      ∃ z u v, V z u = true ∧ W z v = true := by
  constructor
  · intro path
    obtain ⟨A,weightA,agreeA,_,tail⟩ := path.exists_at_weight (k := 2*m)
      (by simp [hammingWeight]) (by simp [hammingWeight]; omega) (pairParity_bottom p V W positive)
    obtain ⟨B,weightB,agreeB,head,_⟩ := tail.exists_at_weight (k := 4*m)
      (by rw [weightA]; omega) (by simp [hammingWeight]; omega) agreeA
    have left := (checkVerifier_true_iff V false A).mp
      (((onParity_pairParity_iff p V W A).mp agreeA).1 weightA)
    have right := (checkVerifier_true_iff W true B).mp
      (((onParity_pairParity_iff p V W B).mp agreeB).2.2 weightB)
    have same := decodeData_eq_of_le head.le left.1 right.1
    exact ⟨decodeData A,decodeWitness false A,decodeWitness true B,left.2.2,by simpa only [same] using right.2.2⟩
  · rintro ⟨z,u,v,left,right⟩
    exact ((pairParity_prefix_iff p V W z positive).mpr ⟨u,left⟩).trans
      ((pairParity_suffix_iff p V W z positive).mpr ⟨v,right⟩)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
