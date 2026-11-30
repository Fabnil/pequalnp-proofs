import CentralEndpointSample
import TripleCheckpointScore
import TripleRankRound

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {m p s t g h k : ℕ} {V W : PairVerifier m}

/-- A triple of equally weighted samples with error at most one third
on the promise and zero error at the all-false word. -/
def CheckpointTripleApproximation (p : ℕ) (V W : PairVerifier m) (s t : ℕ) : Prop :=
  ∃ F : Fin 3 → PivotInput m p → Bool,
    (∀ j, NegationComputes s t (F j)) ∧
    (∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F (fun _ => (1/3 : ℝ)) X ≤ 1/3) ∧
    checkpointPointError V W F (fun _ => (1/3 : ℝ)) (fun _ => false) = 0

theorem exists_triple_endpoint_padding (m : ℕ) :
    ∃ p t : ℕ, 6*m+p+1 = 6*(2^t-1) ∧ 6*m+p ≤ 12*m+5 := by
  let j := (m+1).log2
  have lo : m+1 < 2^(j+1) := Nat.lt_log2_self
  have hi : 2^j ≤ m+1 := Nat.log2_self_le (by omega)
  have cap : 2^(j+1) ≤ 2*(m+1) := by rw [pow_succ]; omega
  exact ⟨6*(2^(j+1)-1)-(6*m+1),j+1,by omega,by omega⟩

private theorem thirdMass_total : (∑ _ : Fin 3, (1/3 : ℝ)) = 1 := by
  norm_num [Finset.sum_const,nsmul_eq_mul]

/-- At the one-third profile, exactly one position in a triple of raw
circuits passes the two-reference-word test. Its transcript threshold
is an exact separator for the conflict-free data. -/
theorem checkpoint_triple_unique_probe (large : 3 ≤ m)
    (shape : 6*m+p+1 = 6*(2^t-1))
    (T : BadMiddleTrack m p) (i₀ i₁ : Fin m)
    (zero : ∀ w, w ≤ 6*m+p-2 → FixedDataPair i₀ false (T.word w))
    (one : ∀ w, 2 ≤ w → FixedDataPair i₁ true (T.word w))
    (D : Fin 3 → Circuit) (fit : ∀ j, Admissible (6*m+p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ t)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W (fun j X => (D j).eval (input X)) (fun _ => (1/3 : ℝ)) X ≤ 1/3)
    (perfect : checkpointPointError (p:=p) V W (fun j X => (D j).eval (input X))
      (fun _ => (1/3 : ℝ)) (fun _ => false) = 0) :
    let q := (3*m+1)/2
    let R j := notTranscriptRank (6*m+p) (D j)
    let passes j := R j (T.word (2*q-1)) < R j (T.word (2*q))
    (∀ j, notCount (D j) = t) ∧ (∃! j, passes j) ∧
    ∀ j, passes j →
      let d z := decide (R j (T.word (2*q-1)) < R j (pivotWord p z))
      SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m t s) d := by
  classical
  let K := 2^t-1
  let M := 3*K
  have shape' : 6*m+p+1 = 2*M := by dsimp [K,M]; omega
  have pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have third : (K : ℝ)/(M : ℝ) = 1/3 := by
    push_cast [M]
    field_simp
  obtain ⟨frequency,counts,correct⟩ := checkpoint_capacity_circuit_samples large shape' T i₀ i₁
    zero one D fit limit (fun _ => (1/3 : ℝ)) (by intro; positivity) thirdMass_total (1/3)
    (by change _ = (K : ℝ)/(M : ℝ); rw [third]; norm_num) error (by
      change _ ≤ (1/3 : ℝ)-(K : ℝ)/(M : ℝ)
      rw [perfect,third,sub_self])
  rw [show ((2^t-1 : ℕ) : ℝ)/(M : ℝ) = 1/3 from third] at frequency
  let q := (3*m+1)/2
  let passes (j : Fin 3) := notTranscriptRank (6*m+p) (D j) (T.word (2*q-1)) <
    notTranscriptRank (6*m+p) (D j) (T.word (2*q))
  change (∑ j, if passes j then (1/3 : ℝ) else 0) = 1/3 at frequency
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at frequency
  have exactlyOne : (Finset.univ.filter passes).card = 1 := by
    have real : ((Finset.univ.filter passes).card : ℝ) = 1 := by linarith
    exact_mod_cast real
  obtain ⟨j,only⟩ := Finset.card_eq_one.mp exactlyOne
  have good_iff (k : Fin 3) : passes k ↔ k = j := by
    rw [← Finset.mem_singleton,← only]
    simp
  refine ⟨fun k => counts k (by positivity),⟨j,(good_iff j).mpr rfl,fun k pass => (good_iff k).mp pass⟩,?_⟩
  exact fun k pass => correct k (by positivity) pass

theorem fixedPivot_of_checkpointTriple (large : 3 ≤ m)
    (shape : 6*m+p+1 = 6*(2^t-1)) (approx : CheckpointTripleApproximation p V W s t) :
    ∃ d, SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m t s) d := by
  classical
  obtain ⟨F,compiled,error,perfect⟩ := approx
  choose D fit limit correct using compiled
  have same (X : PivotInput m p) :
      checkpointPointError V W (fun j X => (D j).eval (input X)) (fun _ => (1/3 : ℝ)) X =
        checkpointPointError V W F (fun _ => (1/3 : ℝ)) X := by
    unfold checkpointPointError
    simp_rw [correct]
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  have different : i₀ ≠ i₁ := by
    intro equal
    exact Nat.zero_ne_one (congrArg Fin.val equal)
  obtain ⟨T,zero,one⟩ := exists_common_bad_middle_track (p:=p) (by omega) i₀ i₁ different
  obtain ⟨_,⟨j,winner,_⟩,valid⟩ := checkpoint_triple_unique_probe large shape T i₀ i₁ zero one
    D fit limit (fun X hx => (same X).trans_le (error X hx)) ((same _).trans perfect)
  exact ⟨_,valid j winner⟩

/-- The three-circuit construction attains the saturated error profile
with no extra assumptions on the conflicting data. -/
theorem checkpoint_triple_of_separator (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1)) (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (branch : SeparatesConflictFree V W d) (small : Cb (Fin m) k d) :
    CheckpointTripleApproximation p V W
      (tripleRankRoundGateBudget (2^t-1) (tripleCheckpointScoreBudget m p g h k)) t := by
  let K := 2^t-1
  have Kpos : 0 < K := by omega
  have shape' : 6*m+p+1 = 2*(3*K) := by omega
  let f := pairParity p (maskedPositive V d) (maskedNegative W d)
  let S := criticalScoreOfCut f (separatorCut p d)
  obtain ⟨complete,_,cap,parity,bottom,tests⟩ :=
    triple_checkpoint_score_of_separator positive shape' left right branch small
  have range (X : PivotInput m p) : S X ≤ 6*K-1 := by
    exact (show S X ≤ 6*m+p from cap X).trans (by omega)
  have compile j := negation_compiles_tripleRankRound K t Kpos (by dsimp [K]; omega) S range tests j
  have same (X : PivotInput m p) (promised : CheckpointPromise p V W X) :
      checkpointPointError V W (tripleRankRound S) (fun _ => (1/3 : ℝ)) X =
        if S X = S (fun _ => false) then 0 else (1/3 : ℝ) := by
    unfold checkpointPointError
    rw [← complete X promised]
    exact tripleRankRound_uniform_error S parity bottom X
  refine ⟨tripleRankRound S,compile,fun X hx => ?_,?_⟩
  · rw [same X hx]
    split <;> norm_num
  · rw [same _ (Or.inl ⟨?_,?_⟩)]
    · simp
    · simp [hammingWeight,show 0 ≠ 2*m by omega]
    · simp [hammingWeight,show 0 ≠ 4*m by omega]

theorem CheckpointTripleApproximation.mono {s' : ℕ}
    (approx : CheckpointTripleApproximation p V W s t) (room : s ≤ s') :
    CheckpointTripleApproximation p V W s' t := by
  obtain ⟨F,compiled,error,perfect⟩ := approx
  exact ⟨F,fun j => (compiled j).mono room,error,perfect⟩

def tripleCheckpointPolynomialBound {R : Type*} [Semiring R] (N g h k : R) : R :=
  (2*N+1)*tripleCheckpointScorePolynomialBound N g h k+6*N+2

theorem tripleCheckpointBudget_le_polynomial (shape : 6*m+p+1 = 6*(2^t-1)) :
    tripleRankRoundGateBudget (2^t-1) (tripleCheckpointScoreBudget m p g h k) ≤
      tripleCheckpointPolynomialBound (6*m+p) g h k := by
  let N := 6*m+p
  let K := 2^t-1
  let A := tripleCheckpointScoreBudget m p g h k
  let B := tripleCheckpointScorePolynomialBound N g h k
  have size : A ≤ B := tripleCheckpointScoreBudget_le_polynomial m p g h k
  have room : K ≤ N := by omega
  change K*A+(K+1)*A+4*K+2*(K+1) ≤ (2*N+1)*B+6*N+2
  calc
    _ = (2*K+1)*A+6*K+2 := by ring
    _ ≤ _ := by gcongr

/-- Each prefix query is represented on a linearly padded cube by
three circuits of a common polynomial size. -/
def PolynomialPrefixTriples {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, 3 ≤ n →
    ∃ p t : ℕ, let m := n+b.eval n
      6*m+p+1 = 6*(2^t-1) ∧ 6*m+p ≤ 12*m+5 ∧
      ∀ i : Fin (b.eval n), CheckpointTripleApproximation p
        (prefixBranch (V n) i true) (prefixBranch (V n) i false) (q.eval n) t

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
