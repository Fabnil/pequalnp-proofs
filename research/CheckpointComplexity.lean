import PrefixBranchCheck
import ExistentialVerifierKSAT
import HammingBandLiteralRails
import PolynomialCliqueTransfer
import PEqualNP.CircuitLowerBounds.L006
import PEqualNP.Library.L032
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly SIZE)
open PEqualNP.Library (P NP)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.ResolutionCover.RationalSimulation (polynomial_eval_mono)
open PEqualNP.Search (KSAT)

/-- A single polynomial in input length and verifier sizes bounds the
size of the critical completions for all verifier pairs. -/
def PolynomialCheckpointCompletions : Prop :=
  ∃ q : Polynomial ℕ, ∀ {m p r g h : ℕ} {V W : PairVerifier m},
    0 < m → 6*m+p+1 = 2*2^r → VerifierCircuit g V → VerifierCircuit h W →
      ∃ f, CheckpointCompletion p V W f ∧ NegationComputes (q.eval (6*m+p+g+h)) r f

def PolynomialPrefixCompletions {b : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, 0 < n →
    ∃ p r : ℕ, let m := n+b.eval n
      6*m+p+1 = 2*2^r ∧ 6*m+p < 12*m ∧
        ∀ i : Fin (b.eval n), ∃ f, CheckpointCompletion p (prefixBranch (V n) i true)
          (prefixBranch (V n) i false) f ∧ NegationComputes (q.eval n) r f

theorem polynomialPrefixCompletions_of_checkpoint_completions
    (bound : PolynomialCheckpointCompletions) {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n)) : PolynomialPrefixCompletions V := by
  obtain ⟨q, compiled⟩ := bound
  let X : Polynomial ℕ := Polynomial.X
  let cap := q.comp (12*(X+b)+2*(g+6*b+4))
  refine ⟨cap, fun n nonzero => ?_⟩
  let m := n+b.eval n
  let G := g.eval n+6*b.eval n+4
  have positive : 0 < m := by omega
  obtain ⟨p, r, shape, near⟩ := exists_critical_padding positive
  refine ⟨p, r, shape, near, fun i => ?_⟩
  obtain ⟨f, complete, fit⟩ := compiled positive shape
    (verifierCircuit_prefixBranch (check n) i true) (verifierCircuit_prefixBranch (check n) i false)
  refine ⟨f, complete, fit.mono ?_⟩
  simp only [cap, Polynomial.eval_comp]
  apply polynomial_eval_mono
  simpa [X, m, G, Nat.two_mul, Nat.add_assoc] using Nat.add_le_add_right near.le (G+G)

/-- For a single fixed verifier family, polynomial critical completion
of the prefix queries suffices for polynomial decision circuits. -/
theorem in_PPoly_of_prefix_completions {L : Language Bool} {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (spec : ∀ n (x : Fin n → Bool), List.ofFn x ∈ L ↔ ∃ w, V n x w = true)
    (bound : PolynomialPrefixCompletions V) :
    L ∈ PPoly := by
  obtain ⟨q, fits⟩ := bound
  let X : Polynomial ℕ := Polynomial.X
  let arity := 12*(X+b)
  let result := 2+b*((X+b)+2*(q+arity)+5)+g
  refine ⟨result, (L019 result.eval L).mpr (fun n => ?_)⟩
  by_cases zero : n = 0
  · subst n
    classical
    let bit := decide (([] : List Bool) ∈ L)
    refine ⟨fun _ => bit, fun x => ?_, ?_⟩
    · simp [bit]
    · obtain ⟨C, fan, size, eval⟩ := hasCircuitSize_of_cb (Cb.const (ι := Fin 0) bit)
      refine ⟨C, fan, size.trans ?_, eval⟩
      simp [result]
      omega
  · let m := n+b.eval n
    have positive : 0 < m := by omega
    obtain ⟨p, r, shape, near, atLength⟩ := fits n (Nat.pos_of_ne_zero zero)
    have decision := cb_hasWitness_of_prefixBranch_completions positive shape (check n) atLength
    obtain ⟨C, fan, size, eval⟩ := hasCircuitSize_of_cb decision
    refine ⟨_, fun x => by simpa using (spec n x).symm, C, fan, size.trans ?_, eval⟩
    have nots : r ≤ 6*m+p := by have := Nat.lt_two_pow_self (n := r); omega
    have arityBound : 6*m+p ≤ arity.eval n := by simpa [arity, X, m] using near.le
    have nBound : r ≤ arity.eval n := nots.trans arityBound
    have actual : fixedPivotSeparatorBudget m r (q.eval n) ≤
        ((X+b)+2*(q+arity)+5).eval n := by
      have value : ((X+b)+2*(q+arity)+5).eval n =
          m+2*(q.eval n+arity.eval n)+5 := by simp [m, X]
      rw [value]
      unfold fixedPivotSeparatorBudget
      omega
    let extraction := fixedPivotSeparatorBudget m r (q.eval n)
    change 1+b.eval n*extraction+g.eval n+1 ≤ result.eval n
    calc
      _ = 2+b.eval n*extraction+g.eval n := by omega
      _ ≤ 2+b.eval n*((X+b)+2*(q+arity)+5).eval n+g.eval n :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (b.eval n) actual) 2) (g.eval n)
      _ = result.eval n := by simp [result]

theorem in_PPoly_of_checkpoint_completions {L : Language Bool}
    (bound : PolynomialCheckpointCompletions) {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (spec : ∀ n (x : Fin n → Bool), List.ofFn x ∈ L ↔ ∃ w, V n x w = true) :
    L ∈ PPoly :=
  in_PPoly_of_prefix_completions V check spec
    (polynomialPrefixCompletions_of_checkpoint_completions bound V check)

/-- A polynomial-size 3-SAT decider produces a common bound for all
critical completions via the branch predicate. -/
theorem polynomialCheckpointCompletions_of_ksat {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) : PolynomialCheckpointCompletions := by
  let X : Polynomial ℕ := Polynomial.X
  let K := 2*q.comp (existentialVerifierWordBudget X X)+3
  let cap := pairParityPolynomialBound X (X+K+1) (X+K+2) K
  refine ⟨cap, fun {m p r g h V W} positive shape left right => ?_⟩
  let d (z : Fin m → Bool) : Bool := decide (∃ w, V z w = true)
  have branch : SeparatesConflictFree V W d := by
    constructor
    · intro z w _ yes
      simp [d, show ∃ u, V z u = true from ⟨w,yes⟩]
    · intro z w free yes
      have absent : ¬ ∃ u, V z u = true := fun existsLeft => free ⟨existsLeft,⟨w,yes⟩⟩
      simp [d, absent]
  let k := 2*q.eval (existentialVerifierWordBudget m g)+3
  have decideBranch : Cb (Fin m) k d := cb_exists_witness_of_ksat small left
  obtain ⟨f, complete, fit⟩ :=
    checkpoint_completion_compiles_of_separator positive shape left right branch decideBranch
  refine ⟨f, complete, fit.mono ?_⟩
  let T := 6*m+p+g+h
  have mCap : m ≤ T := by omega
  have gCap : g ≤ T := by omega
  have hCap : h ≤ T := by omega
  have wordCap : existentialVerifierWordBudget m g ≤ existentialVerifierWordBudget T T := by
    dsimp only [existentialVerifierWordBudget]
    gcongr
  have kCap : k ≤ K.eval T := by
    have evaluates : (existentialVerifierWordBudget X X).eval T =
        existentialVerifierWordBudget T T := by simp [existentialVerifierWordBudget, X]
    simp [K, k, Polynomial.eval_comp, evaluates]
    exact polynomial_eval_mono q wordCap
  change _ ≤ cap.eval T
  simp [cap, X, pairParityPolynomialBound]
  change pairParityPolynomialBound (6*m+p) (g+k+1) (h+k+2) k ≤
    pairParityPolynomialBound T (T+K.eval T+1) (T+K.eval T+2) (K.eval T)
  unfold pairParityPolynomialBound
  gcongr <;> omega

theorem polynomialCheckpointCompletions_of_np_subset_ppoly
    (small : NP ⊆ PPoly) : PolynomialCheckpointCompletions := by
  obtain ⟨q, fit⟩ := small PEqualNP.Library.L032.1
  exact polynomialCheckpointCompletions_of_ksat fit

/-- A superpolynomial lower bound for the critical completions suffices
for P versus NP. Feasibility always holds by the checkpoint theorem. -/
theorem p_ne_np_of_no_polynomial_checkpoint_completions
    (lower : ¬ PolynomialCheckpointCompletions) : P ≠ NP := by
  intro equal
  apply lower
  apply polynomialCheckpointCompletions_of_np_subset_ppoly
  rw [← equal]
  exact PEqualNP.CircuitLowerBounds.L006

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
