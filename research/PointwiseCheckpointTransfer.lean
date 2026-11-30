import PointwiseScoreTransfer
import NPCheckpointEquivalence

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Search (KSAT)
open scoped BigOperators

variable {m p r s : ℕ} {V W : PairVerifier m}

noncomputable def checkpointOneNotError (M : ℕ) : ℝ :=
  1/2-1/(2*(M : ℝ))-1/(4*(M : ℝ)^2)

/-- A finite input-independent distribution with one NOT per sample. -/
def CheckpointOneNotApproximation (p : ℕ) (V W : PairVerifier m) (M s : ℕ) : Prop :=
  ∃ (support : ℕ) (F : Fin support → (Fin (6*m+p) → Bool) → Bool) (mass : Fin support → ℝ),
    (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i = 1) ∧
    (∀ i, NegationComputes s 1 (F i)) ∧
    ∀ X, CheckpointPromise p V W X →
      (∑ i, if F i X = pairParity p V W X then 0 else mass i) ≤ checkpointOneNotError M

def checkpointPointwiseSamples (N M : ℕ) : ℕ := 256*N*M^4+1

def checkpointPointwiseExactBudget (N M s : ℕ) : ℕ :=
  pointwiseExactGateBudget (M-1) (checkpointPointwiseSamples N M) s 1

def checkpointExactPointwiseBudget (M r s : ℕ) : ℕ :=
  perTargetApproxGateBudget (M-1) (s+r)

private theorem oneNotError_scale {M : ℕ} (positive : 0 < M) :
    (M : ℝ)*(1-2*checkpointOneNotError M) = 1+1/(2*(M : ℝ)) := by
  have realPositive : (0 : ℝ) < M := by exact_mod_cast positive
  unfold checkpointOneNotError
  field_simp [ne_of_gt realPositive]
  ring

private theorem oneNotError_parameters {M : ℕ} (large : 2 ≤ M) :
    0 ≤ checkpointOneNotError M ∧
      ((2^1-1 : ℕ) : ℝ) < ((M-1+1 : ℕ) : ℝ)*(1-2*checkpointOneNotError M) ∧
      pointwiseSamplingMargin (M-1) 1 (checkpointOneNotError M) = 1/(8*(M : ℝ)^2) := by
  have pos : 0 < M := by omega
  have realPos : (0 : ℝ) < M := by exact_mod_cast pos
  have realLarge : (2 : ℝ) ≤ M := by exact_mod_cast large
  have sumPred : M-1+1 = M := by omega
  have realPred : ((M-1 : ℕ) : ℝ)+1 = (M : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one,sub_add_cancel]
  have one : ((2^1-1 : ℕ) : ℝ) = 1 := by norm_num
  have scale := oneNotError_scale pos
  have inverse : 1/(2*(M : ℝ)) ≤ (1 : ℝ)/4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))).mpr
    linarith
  have nonneg : 0 ≤ checkpointOneNotError M := by
    have scaled : (M : ℝ)*(1-2*checkpointOneNotError M) ≤ M := by linarith
    have unit : 1-2*checkpointOneNotError M ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_left realPos).mp
      simpa only [mul_one] using scaled
    linarith
  refine ⟨nonneg,?_,?_⟩
  · rw [one,sumPred,scale]
    have extra : 0 < 1/(2*(M : ℝ)) := by positivity
    linarith
  · rw [pointwiseSamplingMargin,one,realPred,scale]
    field_simp [ne_of_gt realPos]
    ring

private theorem oneNotError_enough_samples {M : ℕ} (large : 2 ≤ M) (N : ℕ) :
    (N : ℝ) < (checkpointPointwiseSamples N M : ℝ) *
      (pointwiseSamplingMargin (M-1) 1 (checkpointOneNotError M))^2/4 := by
  have realPos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [(oneNotError_parameters large).2.2]
  have count : (checkpointPointwiseSamples N M : ℝ)*(1/(8*(M : ℝ)^2))^2/4 =
      (N : ℝ)+1/(256*(M : ℝ)^4) := by
    simp only [checkpointPointwiseSamples,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat]
    field_simp [ne_of_gt realPos]
    ring
  rw [count]
  have extra : 0 < 1/(256*(M : ℝ)^4) := by positivity
  linarith

private theorem oneNot_approximation_error_bound {M : ℕ} (large : 2 ≤ M) :
    (((M-1)-(2^1-1) : ℕ) : ℝ)/(2*((M-1 : ℕ) : ℝ)) ≤ checkpointOneNotError M := by
  have realLarge : (2 : ℝ) ≤ M := by exact_mod_cast large
  have realPos : (0 : ℝ) < M := by linarith
  have oneBelow : (0 : ℝ) < (M : ℝ)-1 := by linarith
  have numerator : M-1-(2^1-1) = M-2 := by omega
  rw [numerator,Nat.cast_sub large,Nat.cast_sub (by omega : 1 ≤ M)]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  have difference : checkpointOneNotError M - ((M : ℝ)-2)/(2*((M : ℝ)-1)) =
      ((M : ℝ)+1)/(4*(M : ℝ)^2*((M : ℝ)-1)) := by
    unfold checkpointOneNotError
    field_simp [ne_of_gt realPos, ne_of_gt oneBelow]
    ring
  have nonneg : 0 ≤ ((M : ℝ)+1)/(4*(M : ℝ)^2*((M : ℝ)-1)) := by positivity
  linarith

/-- The one-NOT distribution yields an exact critical completion with
a size bound independent of the support of the distribution. -/
theorem checkpoint_completion_of_oneNotApproximation (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (approx : CheckpointOneNotApproximation p V W (2^r) s) :
    ∃ f, CheckpointCompletion p V W f ∧
      NegationComputes (checkpointPointwiseExactBudget (6*m+p) (2^r) s) r f := by
  let M := 2^r
  have large : 2 ≤ M := by dsimp [M]; omega
  have power : M-1+1 ≤ 2^r := by dsimp [M]; omega
  obtain ⟨support,F,mass,nonneg,total,fit,errors⟩ := approx
  obtain ⟨errorNonneg,strict,_⟩ := oneNotError_parameters large
  exact exact_completion_of_pointwise_error (D := M-1) (r := r) (f := pairParity p V W)
    (CheckpointPromise p V W) F fit mass nonneg total (checkpointOneNotError M)
    errors errorNonneg strict (checkpointPointwiseSamples (6*m+p) M)
    (oneNotError_enough_samples large _) power

/-- A critical exact completion gives a one-NOT distribution on the same promise. -/
theorem checkpoint_oneNotApproximation_of_completion (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) {f : (Fin (6*m+p) → Bool) → Bool}
    (complete : CheckpointCompletion p V W f) (fit : NegationComputes s r f) :
    CheckpointOneNotApproximation p V W (2^r) (checkpointExactPointwiseBudget (2^r) r s) := by
  let M := 2^r
  let D := M-1
  have large : 2 ≤ M := by dsimp [M]; omega
  obtain ⟨F,compiled,errors⟩ := exact_implies_pointwise fit 1
  let reindex := (Fintype.equivFin (PerTargetSeed D)).symm
  refine ⟨Fintype.card (PerTargetSeed D),fun j => F (reindex j),fun _ => perTargetUniformMass D,
    fun _ => perTargetUniformMass_nonneg D,?_,fun j => compiled (reindex j),?_⟩
  · calc
      _ = ∑ _i : PerTargetSeed D, perTargetUniformMass D := reindex.sum_comp _
      _ = 1 := perTargetUniformMass_total D
  · intro X promised
    rw [← complete X promised]
    calc
      _ = ∑ i, if F i X = f X then 0 else perTargetUniformMass D := reindex.sum_comp _
      _ ≤ _ := (errors X).trans (oneNot_approximation_error_bound large)

theorem fixedPivot_of_oneNotApproximation (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (approx : CheckpointOneNotApproximation p V W (2^r) s) :
    ∃ d, SeparatesConflictFree V W d ∧
      Cb (Fin m) (fixedPivotSeparatorBudget m r (checkpointPointwiseExactBudget (6*m+p) (2^r) s)) d := by
  obtain ⟨f,complete,fit⟩ := checkpoint_completion_of_oneNotApproximation positive shape approx
  exact fixedPivot_of_checkpoint_completion positive shape complete fit

theorem CheckpointOneNotApproximation.mono {M Z : ℕ}
    (approx : CheckpointOneNotApproximation p V W M s) (budget : s ≤ Z) :
    CheckpointOneNotApproximation p V W M Z := by
  obtain ⟨support,F,mass,nonneg,total,fit,errors⟩ := approx
  exact ⟨support,F,mass,nonneg,total,fun j => (fit j).mono budget,errors⟩

private def checkpointPointwiseExactEnvelope {R : Type*} [Semiring R] (T s : R) : R :=
  let L := 256*T^5+1
  (2*T+1)*(3*(2*L*(s+1)+(2*L)*(2*L))+2)+6*T+2

private theorem checkpointPointwiseExactBudget_le {N M T s : ℕ}
    (arity : N ≤ T) (pow : M ≤ T) :
    checkpointPointwiseExactBudget N M s ≤ checkpointPointwiseExactEnvelope T s := by
  let L := 256*T^5+1
  let L₀ := checkpointPointwiseSamples N M
  have len : L₀ ≤ L := by
    unfold L₀ L checkpointPointwiseSamples
    calc
      _ ≤ 256*T*T^4+1 := by gcongr
      _ = _ := by ring
  have width : L₀*2 ≤ 2*L := by omega
  have smaller : L₀*2-1 ≤ 2*L := (Nat.sub_le _ _).trans width
  have cap : M-1 ≤ T := (Nat.sub_le _ _).trans pow
  change (2*(M-1)+1)*(3*(L₀*2*(s+1)+(L₀*2)*(L₀*2-1))+2)+6*(M-1)+2 ≤
    (2*T+1)*(3*(2*L*(s+1)+(2*L)*(2*L))+2)+6*T+2
  gcongr

/-- At each input length, one critical padding works for all witness prefix positions. -/
def PolynomialPrefixOneNotApproximations {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, 0 < n →
    ∃ p r : ℕ, let m := n+b.eval n
      6*m+p+1 = 2*2^r ∧ 6*m+p < 12*m ∧
      ∀ i : Fin (b.eval n), CheckpointOneNotApproximation p
        (prefixBranch (V n) i true) (prefixBranch (V n) i false) (2^r) (q.eval n)

theorem polynomialPrefixOneNotApproximations_iff {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) :
    PolynomialPrefixOneNotApproximations V ↔ PolynomialPrefixCompletions V := by
  let T : Polynomial ℕ := 12*(Polynomial.X+b)
  constructor
  · rintro ⟨q,approx⟩
    let cap := checkpointPointwiseExactEnvelope T q
    refine ⟨cap,fun n nonzero => ?_⟩
    obtain ⟨p,r,shape,near,atLength⟩ := approx n nonzero
    let m := n+b.eval n
    have pos : 0 < m := by dsimp [m]; omega
    have arity : 6*m+p ≤ T.eval n := by simpa [T,m] using near.le
    have pow : 2^r ≤ T.eval n := (show 2^r ≤ 6*m+p by omega).trans arity
    refine ⟨p,r,shape,near,fun i => ?_⟩
    obtain ⟨f,complete,fit⟩ := checkpoint_completion_of_oneNotApproximation pos shape (atLength i)
    refine ⟨f,complete,fit.mono ?_⟩
    simpa [cap,checkpointPointwiseExactEnvelope] using
      (checkpointPointwiseExactBudget_le (s := q.eval n) arity pow)
  · rintro ⟨q,compiled⟩
    let cap := (2*T+1)*(q+T)+6*T+2
    refine ⟨cap,fun n nonzero => ?_⟩
    obtain ⟨p,r,shape,near,atLength⟩ := compiled n nonzero
    let m := n+b.eval n
    have pos : 0 < m := by dsimp [m]; omega
    have arity : 6*m+p ≤ T.eval n := by simpa [T,m] using near.le
    have exp : 2^r ≤ 6*m+p := by omega
    have dCap : 2^r-1 ≤ T.eval n := by omega
    have rCap : r ≤ T.eval n := by have := Nat.lt_two_pow_self (n := r); omega
    refine ⟨p,r,shape,near,fun i => ?_⟩
    obtain ⟨f,complete,fit⟩ := atLength i
    apply (checkpoint_oneNotApproximation_of_completion pos shape complete fit).mono
    simp [cap,checkpointExactPointwiseBudget,perTargetApproxGateBudget]
    gcongr

theorem exists_ksat3_oneNot_checkpoint_family :
    ∃ (b g : Polynomial ℕ)
      (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool),
      (∀ n, ChecksWitness (g.eval n) (V n)) ∧
      (∀ n (x : Fin n → Bool), List.ofFn x ∈ KSAT 3 ↔ ∃ w, V n x w = true) ∧
      (NP ⊆ PPoly ↔ PolynomialPrefixOneNotApproximations V) := by
  obtain ⟨b,g,V,check,spec,iffExact⟩ := exists_ksat3_checkpoint_family
  exact ⟨b,g,V,check,spec,iffExact.trans (polynomialPrefixOneNotApproximations_iff V).symm⟩

theorem p_ne_np_of_no_polynomial_prefix_oneNotApproximations {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (lower : ¬ PolynomialPrefixOneNotApproximations V) : P ≠ NP := by
  intro equality
  apply lower
  apply (polynomialPrefixOneNotApproximations_iff V).mpr
  apply polynomialPrefixCompletions_of_checkpoint_completions _ V check
  apply polynomialCheckpointCompletions_of_np_subset_ppoly
  rw [← equality]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
