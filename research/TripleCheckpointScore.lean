import CheckpointValidation
import CriticalScoreCompiler

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

def tripleCheckpointScoreBudget (m p g h k : ℕ) : ℕ :=
  bandGateBudget (6*m+p) 1
    (criticalCutThresholdBudget (6*m+p) (pairParityGateBudget m p (g+k+1) (h+k+2))
      (k+2*hammingWeightThresholdBudget (6*m+p)+4))

def tripleCheckpointScorePolynomialBound {R : Type*} [Semiring R] (N g h k : R) : R :=
  (N+1)*((N+2)^3+38*(6*(N+1)^2+2*(N+1)+1)+4*g+4*h+12*k+116*N+150)

theorem tripleCheckpointScoreBudget_le_polynomial (m p g h k : ℕ) :
    tripleCheckpointScoreBudget m p g h k ≤ tripleCheckpointScorePolynomialBound (6*m+p) g h k := by
  let N := 6*m+p
  have mLe : m ≤ N := by dsimp [N]; omega
  have expand : tripleCheckpointScoreBudget m p g h k =
      (N+1)*((N+2)^3+38*(6*(N+1)^2+2*(N+1)+1)+4*g+4*h+12*k+100*m+16*N+150) := by
    simp only [tripleCheckpointScoreBudget,pairParityGateBudget,twoCheckpointGateBudget,
      hammingWeightThresholdBudget,criticalCutThresholdBudget,bandGateBudget,N,pow_one]
    ring
  rw [expand]
  unfold tripleCheckpointScorePolynomialBound
  change _ ≤ (N+1)*((N+2)^3+38*(6*(N+1)^2+2*(N+1)+1)+4*g+4*h+12*k+116*N+150)
  apply Nat.mul_le_mul_left
  omega

variable {m p M g h k : ℕ} {V W : PairVerifier m} {d : (Fin m → Bool) → Bool}

/-- Efficiently compare a parity score of a checkpoint completion. The
arity may be any positive odd critical shape, without a power-of-two condition. -/
theorem triple_checkpoint_score_of_separator
    (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    (branch : SeparatesConflictFree V W d) (small : Cb (Fin m) k d) :
    let f := pairParity p (maskedPositive V d) (maskedNegative W d)
    let S := criticalScoreOfCut f (separatorCut p d)
    CheckpointCompletion p V W f ∧ Monotone S ∧
      (∀ X, S X ≤ 6*m+p) ∧ (∀ X, S X % 2 = (f X).toNat) ∧
      S (fun _ => false) % 2 = 1 ∧
      ∀ w, MonotoneComputes (tripleCheckpointScoreBudget m p g h k)
        (fun X => decide (w ≤ S X)) := by
  let f := pairParity p (maskedPositive V d) (maskedNegative W d)
  let c := separatorCut p d
  let S := criticalScoreOfCut f c
  have complete : CheckpointCompletion p V W f :=
    (checkpoint_completion_mask_iff p V W d positive).mpr branch
  have masked : Separates (maskedPositive V d) (maskedNegative W d) d := by
    constructor
    · intro z u pass
      simp only [maskedPositive,Bool.and_eq_true] at pass
      exact pass.2
    · intro z v pass
      simp only [maskedNegative,Bool.and_eq_true,Bool.not_eq_true'] at pass
      exact pass.2
  have cut : CriticalCut f c := pairParity_cut_of_separator positive masked
  have mono : Monotone S := criticalScoreOfCut_mono f c cut
  have parity (X : Fin (6*m+p) → Bool) : S X % 2 = (f X).toNat :=
    criticalScoreOfCut_parity f c cut X
  have endpoints : f (fun _ => false) = true ∧ f (fun _ => true) = false :=
    pairParity_endpoints p (maskedPositive V d) (maskedNegative W d) positive (by omega)
  have topParity : OnParity f (fun _ => true) := by
    unfold OnParity
    simp [endpoints.2,hammingWeight,show (6*m+p)%2 = 1 by omega]
  have topValue : S (fun _ => true) = 6*m+p-1 := by
    change criticalScoreOfCut f c (fun _ => true) = _
    simp [criticalScoreOfCut,topParity,cut.top,hammingWeight]
  refine ⟨complete,mono,fun X => ?_,parity,?_,?_⟩
  · have leTop : X ≤ (fun _ => true) := fun i => Bool.le_true (X i)
    exact (mono leTop).trans (topValue.trans_le (Nat.sub_le _ _))
  · simpa only [endpoints.1,Bool.toNat_true] using parity (fun _ => false)
  · intro w
    by_cases zero : w = 0
    · subst w
      simpa only [Nat.zero_le,decide_true] using
        ((NotTranscript.monotone_const (n := 6*m+p) true).mono
          (Nat.zero_le (tripleCheckpointScoreBudget m p g h k)))
    · have data : Cb (Fin m ⊕ Fin m) k (fun X => d (X ∘ Sum.inl)) :=
        Cmp.sel (Sum.inl : Fin m → Fin m ⊕ Fin m) small
      have maskedLeft : VerifierCircuit (g+k+1) (maskedPositive V d) := Cb.and left data
      have maskedRight : VerifierCircuit (h+k+2) (maskedNegative W d) :=
        (Cb.and right (Cb.not data)).mono (by omega)
      exact monotone_criticalScore_threshold cut (Nat.pos_of_ne_zero zero)
        (cb_pairParity p maskedLeft maskedRight) (cb_separatorCut p small)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
