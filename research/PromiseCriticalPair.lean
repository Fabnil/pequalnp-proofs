import FixedPivotSeparator
import CriticalPairEnvelope

namespace PEqualNP.ResolutionCover.SliceComparator

private theorem parityReach_of_agreement_on_interval {n : ℕ}
    {f g : (Fin n → Bool) → Bool} {A B : Fin n → Bool}
    (path : ParityReach f A B)
    (agree : ∀ X, A ≤ X → X ≤ B → OnParity f X → g X = f X) :
    ParityReach g A B := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Y Z prior edge ih =>
    refine (ih (fun X low high parity => agree X low (high.trans edge.1) parity)).tail
      ⟨edge.1, edge.2.1, ?_, ?_⟩
    · exact (agree Y (ParityReach.le prior) edge.1 edge.2.2.1).trans edge.2.2.1
    · exact (agree Z ((ParityReach.le prior).trans edge.1) le_rfl edge.2.2.2).trans edge.2.2.2

namespace CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m p r s : ℕ} {V W : PairVerifier m}

/-- An input word for which the two witness types cannot both occur. -/
def ConflictFree (V W : PairVerifier m) (z : Fin m → Bool) : Prop :=
  ¬ ((∃ u, V z u = true) ∧ ∃ v, W z v = true)

def SeparatesConflictFree (V W : PairVerifier m) (d : (Fin m → Bool) → Bool) : Prop :=
  (∀ z u, ConflictFree V W z → V z u = true → d z = true) ∧
    ∀ z v, ConflictFree V W z → W z v = true → d z = false

/-- At the two verifier weights, only data with a conflict may be freely completed. -/
def CheckpointPromise (p : ℕ) (V W : PairVerifier m) (X : Fin (6*m+p) → Bool) : Prop :=
  (hammingWeight X ≠ 2*m ∧ hammingWeight X ≠ 4*m) ∨ ConflictFree V W (decodeData X)

def CheckpointCompletion (p : ℕ) (V W : PairVerifier m)
    (f : (Fin (6*m+p) → Bool) → Bool) : Prop :=
  ∀ X, CheckpointPromise p V W X → f X = pairParity p V W X

private theorem checkpoint_completion_prefix {f : (Fin (6*m+p) → Bool) → Bool}
    (positive : 0 < m) (complete : CheckpointCompletion p V W f)
    {z : Fin m → Bool} (free : ConflictFree V W z) (witness : ∃ u, V z u = true) :
    ParityReach f (fun _ => false) (pivotWord p z) := by
  apply parityReach_of_agreement_on_interval ((pairParity_prefix_iff p V W z positive).mpr witness)
  intro X _ upper parity
  apply complete
  have weight := hammingWeight_mono upper
  rw [pivotWord_weight] at weight
  by_cases atLower : hammingWeight X = 2*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le upper oneHot (pivot_data_oneHot p z)).trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨atLower, by omega⟩

private theorem checkpoint_completion_suffix {f : (Fin (6*m+p) → Bool) → Bool}
    (positive : 0 < m) (complete : CheckpointCompletion p V W f)
    {z : Fin m → Bool} (free : ConflictFree V W z) (witness : ∃ v, W z v = true) :
    ParityReach f (pivotWord p z) (fun _ => true) := by
  apply parityReach_of_agreement_on_interval ((pairParity_suffix_iff p V W z positive).mpr witness)
  intro X lower _ parity
  apply complete
  have weight := hammingWeight_mono lower
  rw [pivotWord_weight] at weight
  by_cases atUpper : hammingWeight X = 4*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le lower (pivot_data_oneHot p z) oneHot).symm.trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨by omega, atUpper⟩

/-- A critical rank of any completion determines the viable witness type at
every conflict-free data word. -/
theorem rankThreshold_separatesConflictFree_of_checkpoint_completion
    {f : (Fin (6*m+p) → Bool) → Bool} (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (complete : CheckpointCompletion p V W f)
    (R : (Fin (6*m+p) → Bool) → ℕ) (mono : Monotone R)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → R X < R Y)
    (cap : ∀ X, R X < 2^r) :
    SeparatesConflictFree V W (fun z => rankThreshold R ((3*m+1)/2-1) (pivotWord p z)) := by
  obtain ⟨oldBottom, oldTop⟩ := pairParity_endpoints p V W positive (by omega)
  have bottom : f (fun _ => false) = true := (complete _ (Or.inl (by
    simp [hammingWeight]
    omega))).trans oldBottom
  have top : f (fun _ => true) = false := (complete _ (Or.inl (by
    simp [hammingWeight]
    omega))).trans oldTop
  have cut := criticalCutOfRank_valid f R bottom top shape mono drops cap
  have atPivot (z : Fin m → Bool) :
      rankThreshold R ((3*m+1)/2-1) (pivotWord p z) =
        criticalCutOfRank f R (pivotWord p z) := by
    have agrees := complete (pivotWord p z) (Or.inl (by rw [pivotWord_weight]; omega))
    rw [← criticalCutOfRank_pivot_eq_threshold p V W R z positive]
    simp only [criticalCutOfRank, agrees]
  constructor
  · intro z u free accepted
    exact (atPivot z).trans
      (cut.true_of_parity_prefix (checkpoint_completion_prefix positive complete free ⟨u, accepted⟩))
  · intro z v free accepted
    exact (atPivot z).trans
      (cut.false_of_parity_suffix (checkpoint_completion_suffix positive complete free ⟨v, accepted⟩))

/-- A small critical completion determines a small branch selector. The
function may be completed arbitrarily at the unspecified vertices. -/
theorem fixedPivot_of_checkpoint_completion {f : (Fin (6*m+p) → Bool) → Bool}
    (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (complete : CheckpointCompletion p V W f) (source : NegationComputes s r f) :
    ∃ d, SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m r s) d := by
  obtain ⟨R, mono, drops, cap, tests, _⟩ := monotone_rank_guards_of_negationComputes source
  refine ⟨_, rankThreshold_separatesConflictFree_of_checkpoint_completion
    positive shape complete R mono drops cap, ?_⟩
  exact (cb_pivotWord_comp ((tests ((3*m+1)/2-1)).toCb)).mono
    (by unfold fixedPivotSeparatorBudget; omega)

private def maskedPositive (V : PairVerifier m) (d : (Fin m → Bool) → Bool) :
    PairVerifier m := fun z u => V z u && d z

private def maskedNegative (W : PairVerifier m) (d : (Fin m → Bool) → Bool) :
    PairVerifier m := fun z v => W z v && !d z

private theorem masked_pair_separated (V W : PairVerifier m) (d : (Fin m → Bool) → Bool) :
    Separates (maskedPositive V d) (maskedNegative W d) d := by
  constructor
  · intro z u accepted
    simp only [maskedPositive, Bool.and_eq_true] at accepted
    exact accepted.2
  · intro z v accepted
    simp only [maskedNegative, Bool.and_eq_true, Bool.not_eq_true'] at accepted
    exact accepted.2

private theorem checkVerifier_congr_at (right : Bool) (X : Fin (6*m+p) → Bool)
    {A B : PairVerifier m}
    (same : A (decodeData X) (decodeWitness right X) = B (decodeData X) (decodeWitness right X)) :
    checkVerifier A right X = checkVerifier B right X := by
  simp only [checkVerifier, same]

private theorem checkpoint_completion_mask (p : ℕ) {d : (Fin m → Bool) → Bool}
    (branch : SeparatesConflictFree V W d) :
    CheckpointCompletion p V W (pairParity p (maskedPositive V d) (maskedNegative W d)) := by
  rintro X (⟨outsideLower, outsideUpper⟩ | free)
  · simp [pairParity, twoCheckpointParity, outsideLower, outsideUpper]
  · have lower : maskedPositive V d (decodeData X) (decodeWitness false X) =
        V (decodeData X) (decodeWitness false X) := by
      cases accepted : V (decodeData X) (decodeWitness false X)
      · simp [maskedPositive, accepted]
      · simp [maskedPositive, accepted, branch.1 _ _ free accepted]
    have upper : maskedNegative W d (decodeData X) (decodeWitness true X) =
        W (decodeData X) (decodeWitness true X) := by
      cases accepted : W (decodeData X) (decodeWitness true X)
      · simp [maskedNegative, accepted]
      · simp [maskedNegative, accepted, branch.2 _ _ free accepted]
    simp only [pairParity, twoCheckpointParity, checkVerifier_congr_at false X lower,
      checkVerifier_congr_at true X upper]

/-- The checkpoint promise always admits a critical-budget completion. -/
theorem checkpoint_completion_feasible (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r) :
    ∃ f s, CheckpointCompletion p V W f ∧ NegationComputes s r f := by
  classical
  let d (z : Fin m → Bool) : Bool := decide (∃ u, V z u = true)
  have branch : SeparatesConflictFree V W d := by
    constructor
    · intro z u _ accepted
      simp [d, show ∃ u, V z u = true from ⟨u, accepted⟩]
    · intro z v free accepted
      have absent : ¬ ∃ u, V z u = true := fun existsLeft => free ⟨existsLeft, ⟨v, accepted⟩⟩
      simp [d, absent]
  have sep := masked_pair_separated V W d
  have disjoint : DisjointWitnesses (maskedPositive V d) (maskedNegative W d) := by
    intro z u v accepted
    apply Bool.eq_false_of_not_eq_true
    intro rejected
    have yes := sep.1 z u accepted
    have no := sep.2 z v rejected
    simp [yes] at no
  obtain ⟨s, compiled⟩ := (exists_pairParity_negation_iff positive shape).mpr disjoint
  exact ⟨_, s, checkpoint_completion_mask p branch, compiled⟩

/-- A small branch selector gives a polynomial-size critical completion.
The mask uses the selector's bit at both checkpoints. -/
theorem checkpoint_completion_compiles_of_separator {g h k : ℕ}
    (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (branch : SeparatesConflictFree V W d) (small : Cb (Fin m) k d) :
    ∃ f, CheckpointCompletion p V W f ∧
      NegationComputes (pairParityPolynomialBound (6*m+p) (g+k+1) (h+k+2) k) r f := by
  have data : Cb (Fin m ⊕ Fin m) k (fun z => d (z ∘ Sum.inl)) :=
    Cmp.sel (Sum.inl : Fin m → Fin m ⊕ Fin m) small
  have positiveCheck : VerifierCircuit (g+k+1) (maskedPositive V d) := Cb.and left data
  have negativeCheck : VerifierCircuit (h+k+2) (maskedNegative W d) :=
    (Cb.and right (Cb.not data)).mono (by omega)
  have source := pairParity_negation_compiles_of_separator positive shape
    positiveCheck negativeCheck (masked_pair_separated V W d) small
  obtain ⟨C, fit, nots, correct⟩ := source
  have size := pairParityNegationBudget_le_polynomial
    (g := g+k+1) (h := h+k+2) (k := k) shape
  exact ⟨_, checkpoint_completion_mask p branch,
    C, ⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2.trans size⟩, nots, correct⟩

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
