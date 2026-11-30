import CheckpointRankAverage

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {n s t M : ℕ} {I : Type*} [Fintype I]

/-- On the full parity chain, the expected number of intact drops is at
least `M*(1-2*ε)`. An implementation with t NOT gates can have at most
`2^t-1` such drops on any sample. -/
theorem parity_pointwise_error_ge (shape : n+1 = 2*M)
    (C : I → Circuit) (fit : ∀ i, Admissible n s (C i)) (nots : ∀ i, notCount (C i) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (ε : ℝ) (pointError : ∀ X : Fin n → Bool,
      (∑ i, if (C i).eval (input X) = decide (hammingWeight X % 2 = 0) then 0 else mass i) ≤ ε) :
    ((M : ℝ)-((2^t-1 : ℕ) : ℝ))/(2*M) ≤ ε := by
  let f (X : Fin n → Bool) : Bool := decide (hammingWeight X % 2 = 0)
  let A : Fin n → Bool := fun _ => false
  let B : Fin n → Bool := fun _ => true
  let R (i : I) := notTranscriptRank n (C i)
  have path : ParityReach f A B := parityReach_of_interval (fun _ => Bool.false_le _) (fun _ _ _ => rfl)
  have counted := averaged_rank_gap_of_parityReach (k := M) path rfl
    (by simp [A, hammingWeight]) (by simpa [A, B, hammingWeight] using shape.symm)
    (fun i X => (C i).eval (input X)) R
    (fun i => (notTranscriptRank_order (C i) (fit i)).1)
    (fun i => (notTranscriptRank_order (C i) (fit i)).2)
    mass nonneg total ε (fun X _ _ _ => pointError X)
  have capped : (∑ i, mass i*((R i B : ℝ)-(R i A : ℝ))) ≤ ((2^t-1 : ℕ) : ℝ) := calc
    _ ≤ ∑ i, mass i*((2^t-1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have below := (notTranscriptRank_lt (C i) B).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (nots i))
      have upper : (R i B : ℝ) ≤ ((2^t-1 : ℕ) : ℝ) := by
        exact_mod_cast (show R i B ≤ 2^t-1 from by dsimp [R]; omega)
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Nat.cast_nonneg _)).trans upper) (nonneg i)
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]
  have positive : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from by omega)
  apply (div_le_iff₀ (show 0 < 2*(M : ℝ) by positivity)).mpr
  linarith [counted.trans capped]

end PEqualNP.ResolutionCover.SliceComparator

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {m r s t : ℕ} {I : Type*} [Fintype I]

/-- Below the worst-case parity error a threshold on the mean probe rank
separates the two witness types wherever one of them is forced. -/
theorem expectedCheckpointRank_separates (V W : PairVerifier m)
    (positive : 0 < m) (center : 3*m+1 = 2^r)
    (C : I → Circuit) (fit : ∀ i, Admissible (6*m+1) s (C i)) (nots : ∀ i, notCount (C i) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (pointError : ∀ X, CheckpointPromise 1 V W X →
      (∑ i, if (C i).eval (input X) = pairParity 1 V W X then 0 else mass i) ≤ ε)
    (margin : ((2^t-1 : ℕ) : ℝ)/2 < ((2^r/2 : ℕ) : ℝ)*(1-2*ε)) :
    SeparatesConflictFree V W
      (fun z => decide (((2^t-1 : ℕ) : ℝ)/2 < expectedCheckpointRank 1 C mass z)) := by
  classical
  constructor
  · intro z u free valid
    have lower := expected_checkpoint_rank_ge_of_left V W positive center z free ⟨u,valid⟩
      C fit mass nonneg total ε pointError
    exact decide_eq_true (margin.trans_le lower)
  · intro z w free valid
    have upper := expected_checkpoint_rank_le_of_right V W positive center z free ⟨w,valid⟩
      C fit nots mass nonneg total ε pointError
    apply Bool.eq_false_of_not_eq_true
    intro high
    have := decide_eq_true_eq.mp high
    linarith

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
