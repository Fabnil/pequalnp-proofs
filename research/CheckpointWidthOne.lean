import CriticalScoreCompiler
import CheckpointValidation
import DropRankNearFischer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m p r g h k : ℕ} {V W : PairVerifier m}

def pairParityWidthOneBudget (m p g h k : ℕ) : ℕ :=
  let n := 6*m+p
  criticalScorePolynomialBound n (pairParityGateBudget m p g h)
    (k+2*hammingWeightThresholdBudget n+4)

theorem pairParity_negation_compiles_width_one (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (separated : Separates V W d) (small : Cb (Fin m) k d) :
    NegationComputes (pairParityWidthOneBudget m p g h k) r (pairParity p V W) := by
  have fit := negation_compiles_of_criticalCut_width_one shape le_rfl
    (pairParity_cut_of_separator positive separated) (cb_pairParity p left right)
    (cb_separatorCut p small)
  exact fit.mono (criticalScoreNegationBudget_le_polynomial shape)

/-- Each monotone guard of the new compiler has only two variable weight
layers. The witness-choice predicate supplies the cut. -/
theorem checkpoint_completion_compiles_width_one (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (branch : SeparatesConflictFree V W d) (small : Cb (Fin m) k d) :
    ∃ f, CheckpointCompletion p V W f ∧
      NegationComputes (pairParityWidthOneBudget m p (g+k+1) (h+k+2) k) r f := by
  have data : Cb (Fin m ⊕ Fin m) k (fun z => d (z ∘ Sum.inl)) :=
    Cmp.sel (Sum.inl : Fin m → Fin m ⊕ Fin m) small
  have positiveCheck : VerifierCircuit (g+k+1) (maskedPositive V d) := Cb.and left data
  have negativeCheck : VerifierCircuit (h+k+2) (maskedNegative W d) :=
    (Cb.and right (Cb.not data)).mono (by omega)
  have separated : Separates (maskedPositive V d) (maskedNegative W d) d := by
    constructor
    · intro z u accepted
      simp only [maskedPositive, Bool.and_eq_true] at accepted
      exact accepted.2
    · intro z w accepted
      simp only [maskedNegative, Bool.and_eq_true, Bool.not_eq_true'] at accepted
      exact accepted.2
  exact ⟨_, (checkpoint_completion_mask_iff p V W d positive).mpr branch,
    pairParity_negation_compiles_width_one positive shape positiveCheck negativeCheck separated small⟩

/-- An instance-independent candidate suffices in the validity reduction. -/
theorem fixedUniversalCheckpoint_candidate_width_one (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) :
    NegationComputes (pairParityWidthOneBudget m p 1 1 1) r
      (pairParity (m := m) p (fun _ _ => false) (fun _ _ => false)) := by
  have separated : Separates (m := m) (fun _ _ => false) (fun _ _ => false) (fun _ => false) :=
    ⟨by simp, fun _ _ _ => rfl⟩
  exact pairParity_negation_compiles_width_one positive shape
    (Cb.const false) (Cb.const false) separated (Cb.const false)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
