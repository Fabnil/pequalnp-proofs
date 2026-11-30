import EndpointBudgetTransfer
import EndpointWeightedRound
import NPCheckpointEquivalence

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Search (KSAT)
open scoped BigOperators

variable {m p r s : ℕ} {V W : PairVerifier m}

def CheckpointEndpointApproximation (p : ℕ) (V W : PairVerifier m) (M s : ℕ) : Prop :=
  ∃ (support : ℕ) (F : Fin support → (Fin (6*m+p) → Bool) → Bool) (mass : Fin support → ℝ),
    (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i = 1) ∧
    (∀ i, NegationComputes s 1 (F i)) ∧
    (∀ X, CheckpointPromise p V W X →
      endpointError (pairParity p V W) F mass X ≤ endpointRoundBoundaryError M) ∧
    endpointError (pairParity p V W) F mass (fun _ => false) ≤
      endpointRoundBoundaryError M-1/(M : ℝ)

def checkpointEndpointSamples (N M : ℕ) : ℕ := 64*(N+1)*M^2*(M+1)^2+1

def checkpointEndpointExactBudget (N M s : ℕ) : ℕ :=
  pointwiseExactGateBudget (M-1) (checkpointEndpointSamples N M) s 1

def checkpointExactEndpointBudget (r s : ℕ) : ℕ := 3*(s+r)+8

private theorem checkpoint_endpoint_anchors (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r) :
    CheckpointPromise p V W (fun _ => false) ∧ CheckpointPromise p V W (fun _ => true) ∧
      pairParity p V W (fun _ => false) = true ∧ pairParity p V W (fun _ => true) = false := by
  have odd : (6*m+p)%2 = 1 := by omega
  obtain ⟨low,high⟩ := pairParity_endpoints p V W positive odd
  refine ⟨Or.inl ?_,Or.inl ?_,low,high⟩
  · simp [hammingWeight,show 0 ≠ 2*m by omega,show 0 ≠ 4*m by omega]
  · simp [hammingWeight,show 6*m+p ≠ 2*m by omega,show 6*m+p ≠ 4*m by omega]

private theorem endpoint_error_balance {M : ℕ} (pos : 0 < M) :
    2*endpointRoundBoundaryError M = ((M-1 : ℕ) : ℝ)*(1-2*endpointRoundBoundaryError M) := by
  have realPositive : (0 : ℝ) < M := by exact_mod_cast pos
  unfold endpointRoundBoundaryError
  rw [Nat.cast_sub (show 1 ≤ M by omega),Nat.cast_one]
  field_simp [ne_of_gt realPositive]
  ring

private theorem checkpoint_endpoint_sample_room {M : ℕ} (pos : 0 < M) (N : ℕ) :
    (N : ℝ)+1 < (checkpointEndpointSamples N M : ℝ) *
      ((1/(M : ℝ))/(4*(((M-1 : ℕ) : ℝ)+((2^1 : ℕ) : ℝ))))^2/4 := by
  have realPositive : (0 : ℝ) < M := by exact_mod_cast pos
  have nextPositive : 0 < (M : ℝ)+1 := by positivity
  have denominator : ((M-1 : ℕ) : ℝ)+((2^1 : ℕ) : ℝ) = (M : ℝ)+1 := by
    rw [Nat.cast_sub (show 1 ≤ M by omega)]
    norm_num
    ring
  rw [denominator]
  have exactValue : (checkpointEndpointSamples N M : ℝ) *
      ((1/(M : ℝ))/(4*((M : ℝ)+1)))^2/4 =
      (N : ℝ)+1+1/(64*(M : ℝ)^2*((M : ℝ)+1)^2) := by
    simp only [checkpointEndpointSamples,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat]
    field_simp [ne_of_gt realPositive,ne_of_gt nextPositive]
    ring
  rw [exactValue]
  have extra : 0 < 1/(64*(M : ℝ)^2*((M : ℝ)+1)^2) := by positivity
  linarith

/-- Boundary pointwise error plus the bottom improvement gives an exact completion. -/
theorem checkpoint_completion_of_endpointApproximation (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (approx : CheckpointEndpointApproximation p V W (2^r) s) :
    ∃ f, CheckpointCompletion p V W f ∧
      NegationComputes (checkpointEndpointExactBudget (6*m+p) (2^r) s) r f := by
  let M := 2^r
  let ε := endpointRoundBoundaryError M
  let η : ℝ := 1/(M : ℝ)
  have pos : 0 < M := by dsimp [M]; omega
  have realPos : (0 : ℝ) < M := by exact_mod_cast pos
  have realOne : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have εNonneg : 0 ≤ ε := div_nonneg (sub_nonneg.mpr realOne) (by positivity)
  have ηPos : 0 < η := by dsimp [η]; positivity
  have power : M-1+1 ≤ 2^r := by dsimp [M]; omega
  obtain ⟨bottomOn,topOn,bottom,top⟩ :=
    checkpoint_endpoint_anchors (V := V) (W := W) positive shape
  obtain ⟨support,F,mass,nonneg,total,compiled,error,bottomError⟩ := approx
  have capacity : (∑ i, mass i*((2^(1 : ℕ)-1 : ℕ) : ℝ)) = 1 := by
    simpa using total
  have deficit : (∑ i, mass i*((2^(1 : ℕ)-1 : ℕ) : ℝ))-1+(ε-η)+ε+η ≤
      ((M-1 : ℕ) : ℝ)*(1-2*ε) := by
    rw [capacity,← endpoint_error_balance pos]
    change 1-1+(ε-η)+ε+η ≤ 2*ε
    linarith
  have anchors (X : Fin (6*m+p) → Bool) :
      (fun _ => false) ≤ X ∧ X ≤ (fun _ => true) :=
    ⟨fun i => Bool.false_le (X i), fun i => Bool.le_true (X i)⟩
  exact exact_completion_of_endpoint_budget (D := M-1) (t := 1) (r := r)
    (pairParity p V W) (CheckpointPromise p V W) F (fun _ => 1) (fun _ => le_rfl)
    compiled mass nonneg total ε (ε-η) ε η εNonneg ηPos error
    (fun _ => false) (fun _ => true) (fun X _ => anchors X) bottomOn bottom top bottomError
    (error _ topOn) deficit (checkpointEndpointSamples (6*m+p) M)
    (checkpoint_endpoint_sample_room pos _) power

/-- Exact completion gives a uniform distribution of (2M) one-NOT samples. -/
theorem checkpoint_uniformEndpointApproximation_of_completion (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) {f : (Fin (6*m+p) → Bool) → Bool}
    (complete : CheckpointCompletion p V W f) (fit : NegationComputes s r f) :
    let M := 2^r
    ∃ F : Fin (2*M) → (Fin (6*m+p) → Bool) → Bool,
      (∀ i, NegationComputes (checkpointExactEndpointBudget r s) 1 (F i)) ∧
      (∀ X, CheckpointPromise p V W X →
        endpointError (pairParity p V W) F (fun _ => endpointRoundMass M) X ≤
          endpointRoundBoundaryError M) ∧
      endpointError (pairParity p V W) F (fun _ => endpointRoundMass M) (fun _ => false) =
        endpointRoundBoundaryError M-1/(M : ℝ) := by
  let M := 2^r
  have large : 3 ≤ 2^r := by omega
  obtain ⟨on,_,bottom,_⟩ := checkpoint_endpoint_anchors (V := V) (W := W) positive shape
  obtain ⟨F,compiled,error,improved⟩ := endpoint_round_from_exact fit large ((complete _ on).trans bottom)
  refine ⟨F,compiled,?_ ,?_⟩
  · intro X promised
    change (∑ i, if F i X = pairParity p V W X then 0 else endpointRoundMass M) ≤ _
    rw [← complete X promised]
    exact error X
  · change (∑ i, if F i (fun _ => false) = pairParity p V W (fun _ => false) then
      0 else endpointRoundMass M) = _
    rw [← complete _ on]
    exact improved

theorem checkpoint_endpointApproximation_of_completion (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) {f : (Fin (6*m+p) → Bool) → Bool}
    (complete : CheckpointCompletion p V W f) (fit : NegationComputes s r f) :
    CheckpointEndpointApproximation p V W (2^r) (checkpointExactEndpointBudget r s) := by
  let M := 2^r
  have pos : 0 < M := by dsimp [M]; omega
  obtain ⟨F,compiled,error,improved⟩ :=
    checkpoint_uniformEndpointApproximation_of_completion positive shape complete fit
  exact ⟨2*M,F,fun _ => endpointRoundMass M,fun _ => endpointRoundMass_nonneg M,
    endpointRoundMass_total pos,compiled,error,improved.le⟩

theorem fixedPivot_of_endpointApproximation (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (approx : CheckpointEndpointApproximation p V W (2^r) s) :
    ∃ d, SeparatesConflictFree V W d ∧
      Cb (Fin m) (fixedPivotSeparatorBudget m r (checkpointEndpointExactBudget (6*m+p) (2^r) s)) d := by
  obtain ⟨f,complete,fit⟩ := checkpoint_completion_of_endpointApproximation positive shape approx
  exact fixedPivot_of_checkpoint_completion positive shape complete fit

theorem CheckpointEndpointApproximation.mono {M Z : ℕ}
    (approx : CheckpointEndpointApproximation p V W M s) (budget : s ≤ Z) :
    CheckpointEndpointApproximation p V W M Z := by
  obtain ⟨support,F,mass,nonneg,total,fit,error,improved⟩ := approx
  exact ⟨support,F,mass,nonneg,total,fun i => (fit i).mono budget,error,improved⟩

private def checkpointEndpointExactEnvelope {R : Type*} [Semiring R] (T s : R) : R :=
  let L := 64*(T+1)*T^2*(T+1)^2+1
  (2*T+1)*(3*(2*L*(s+1)+(2*L)*(2*L))+2)+6*T+2

private theorem checkpointEndpointExactBudget_le {N M T s : ℕ}
    (arity : N ≤ T) (pow : M ≤ T) :
    checkpointEndpointExactBudget N M s ≤ checkpointEndpointExactEnvelope T s := by
  let L := 64*(T+1)*T^2*(T+1)^2+1
  let L₀ := checkpointEndpointSamples N M
  have len : L₀ ≤ L := by
    unfold L₀ L checkpointEndpointSamples
    gcongr
  have width : L₀*2 ≤ 2*L := by omega
  have smaller : L₀*2-1 ≤ 2*L := (Nat.sub_le _ _).trans width
  have cap : M-1 ≤ T := (Nat.sub_le _ _).trans pow
  change (2*(M-1)+1)*(3*(L₀*2*(s+1)+(L₀*2)*(L₀*2-1))+2)+6*(M-1)+2 ≤
    (2*T+1)*(3*(2*L*(s+1)+(2*L)*(2*L))+2)+6*T+2
  gcongr

/-- Polynomial one-NOT samples at the boundary, with the required bottom gain. -/
def PolynomialPrefixEndpointApproximations {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, 0 < n →
    ∃ p r : ℕ, let m := n+b.eval n
      6*m+p+1 = 2*2^r ∧ 6*m+p < 12*m ∧
      ∀ i : Fin (b.eval n), CheckpointEndpointApproximation p
        (prefixBranch (V n) i true) (prefixBranch (V n) i false) (2^r) (q.eval n)

theorem polynomialPrefixEndpointApproximations_iff {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) :
    PolynomialPrefixEndpointApproximations V ↔ PolynomialPrefixCompletions V := by
  let T : Polynomial ℕ := 12*(Polynomial.X+b)
  constructor
  · rintro ⟨q,approx⟩
    let cap := checkpointEndpointExactEnvelope T q
    refine ⟨cap,fun n nonzero => ?_⟩
    obtain ⟨p,r,shape,near,atLength⟩ := approx n nonzero
    let m := n+b.eval n
    have pos : 0 < m := by dsimp [m]; omega
    have arity : 6*m+p ≤ T.eval n := by simpa [T,m] using near.le
    have pow : 2^r ≤ T.eval n := (show 2^r ≤ 6*m+p by omega).trans arity
    refine ⟨p,r,shape,near,fun i => ?_⟩
    obtain ⟨f,complete,fit⟩ := checkpoint_completion_of_endpointApproximation pos shape (atLength i)
    refine ⟨f,complete,fit.mono ?_⟩
    simpa [cap,checkpointEndpointExactEnvelope] using
      (checkpointEndpointExactBudget_le (s := q.eval n) arity pow)
  · rintro ⟨q,compiled⟩
    let cap := 3*(q+T)+8
    refine ⟨cap,fun n nonzero => ?_⟩
    obtain ⟨p,r,shape,near,atLength⟩ := compiled n nonzero
    let m := n+b.eval n
    have pos : 0 < m := by dsimp [m]; omega
    have arity : 6*m+p ≤ T.eval n := by simpa [T,m] using near.le
    have rCap : r ≤ T.eval n := by have := Nat.lt_two_pow_self (n := r); omega
    refine ⟨p,r,shape,near,fun i => ?_⟩
    obtain ⟨f,complete,fit⟩ := atLength i
    apply (checkpoint_endpointApproximation_of_completion pos shape complete fit).mono
    simp [cap,checkpointExactEndpointBudget]
    omega

theorem exists_ksat3_endpoint_checkpoint_family :
    ∃ (b g : Polynomial ℕ)
      (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool),
      (∀ n, ChecksWitness (g.eval n) (V n)) ∧
      (∀ n (x : Fin n → Bool), List.ofFn x ∈ KSAT 3 ↔ ∃ w, V n x w = true) ∧
      (NP ⊆ PPoly ↔ PolynomialPrefixEndpointApproximations V) := by
  obtain ⟨b,g,V,check,spec,iffExact⟩ := exists_ksat3_checkpoint_family
  exact ⟨b,g,V,check,spec,iffExact.trans (polynomialPrefixEndpointApproximations_iff V).symm⟩

theorem p_ne_np_of_no_polynomial_prefix_endpointApproximations {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (lower : ¬ PolynomialPrefixEndpointApproximations V) : P ≠ NP := by
  intro equality
  apply lower
  apply (polynomialPrefixEndpointApproximations_iff V).mpr
  apply polynomialPrefixCompletions_of_checkpoint_completions _ V check
  apply polynomialCheckpointCompletions_of_np_subset_ppoly
  rw [← equality]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
