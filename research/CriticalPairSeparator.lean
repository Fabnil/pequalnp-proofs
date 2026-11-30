import CriticalPairLayout
import ParityReachInterval
import NearFischerSaturatedOrdinary

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m p h : ℕ}

def Separates (V W : PairVerifier m) (d : (Fin m → Bool) → Bool) : Prop :=
  (∀ z u, V z u = true → d z = true) ∧ ∀ z v, W z v = true → d z = false

/-- Use the separator between the two verifier layers and constants outside. -/
def separatorCut (p : ℕ) (d : (Fin m → Bool) → Bool) (X : Fin (6*m+p) → Bool) : Bool :=
  decide (hammingWeight X < 2*m) || (decide (hammingWeight X < 4*m) && d (decodeData X))

theorem separatorCut_pivot (p : ℕ) (d : (Fin m → Bool) → Bool) (positive : 0 < m)
    (z : Fin m → Bool) : separatorCut p d (pivotWord p z) = d z := by
  have past : ¬ 3*m < 2*m := by omega
  have before : 3*m < 4*m := by omega
  simp [separatorCut, past, before]

/-- The separator extends to a cut when parity vertices check the correct
verifier on each boundary and retain a one-hot data word between them. -/
theorem separatorCut_criticalCut (p : ℕ) (positive : 0 < m)
    {f : (Fin (6*m+p) → Bool) → Bool} {V W : PairVerifier m} {d : (Fin m → Bool) → Bool}
    (lo : ∀ X, OnParity f X → hammingWeight X = 2*m → checkVerifier V false X = true)
    (hi : ∀ X, OnParity f X → hammingWeight X = 4*m → checkVerifier W true X = true)
    (legal : ∀ X, OnParity f X → 2*m ≤ hammingWeight X → hammingWeight X ≤ 4*m → oneHotAt dataPort X)
    (separates : Separates V W d) : CriticalCut f (separatorCut p d) := by
  constructor
  · have before : 0 < 2*m := by omega
    simp [separatorCut, hammingWeight, before]
  · have pastLow : ¬ 6*m+p < 2*m := by omega
    have pastHigh : ¬ 6*m+p < 4*m := by omega
    simp [separatorCut, hammingWeight, pastLow, pastHigh]
  · intro X Y order next parityX parityY
    apply Bool.le_iff_imp.mpr
    simp only [separatorCut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro accepted
    by_cases lowX : hammingWeight X < 2*m
    · by_cases lowY : hammingWeight Y < 2*m
      · exact Or.inl lowY
      · have lowerEdge : hammingWeight Y = 2*m := by omega
        have checked := (checkVerifier_true_iff V false Y).mp (lo Y parityY lowerEdge)
        exact Or.inr ⟨by omega, separates.1 _ _ checked.2.2⟩
    · have active := accepted.resolve_left lowX
      have validX := legal X parityX (by omega) (by omega)
      by_cases highY : hammingWeight Y < 4*m
      · have validY := legal Y parityY (by omega) (by omega)
        have same := decodeData_eq_of_le order validX validY
        exact Or.inr ⟨highY, (congrArg d same).symm.trans active.2⟩
      · have upperEdge : hammingWeight Y = 4*m := by omega
        have validY := legal Y parityY (by omega) upperEdge.le
        have same := decodeData_eq_of_le order validX validY
        have checked := (checkVerifier_true_iff W true Y).mp (hi Y parityY upperEdge)
        have noY := separates.2 _ _ checked.2.2
        exact Bool.noConfusion (active.2.symm.trans ((congrArg d same).trans noY))

/-- The cut adds two weight comparisons and a constant number of Boolean gates. -/
theorem cb_separatorCut (p : ℕ) {d : (Fin m → Bool) → Bool} (source : Cb (Fin m) h d) :
    Cb (Fin (6*m+p)) (h+2*hammingWeightThresholdBudget (6*m+p)+4) (separatorCut p d) := by
  let n := 6*m+p
  have data : Cb (Fin n) h (fun X => d (decodeData X)) := by
    unfold decodeData
    exact Cmp.sel (fun i : Fin m => (dataPort (p := p) i 1 : Fin n)) source
  have lower := Cb.not (cb_hammingWeight_threshold n (2*m))
  have upper := Cb.not (cb_hammingWeight_threshold n (4*m))
  change Cb (Fin n) (h+2*hammingWeightThresholdBudget n+4) (separatorCut p d)
  apply Cb.congr ((Cb.or lower (Cb.and upper data)).mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [separatorCut, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_le]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
