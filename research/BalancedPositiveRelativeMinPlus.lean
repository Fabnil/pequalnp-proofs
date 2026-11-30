import BalancedCliquePositiveProbe
import BalancedMinPlusApproximation
import MinPlusBooleanThresholdCompiler

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open BinaryWeights (cliqueDecision)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial

/-- The relative guarantee is only required when the minimum is positive. -/
def PositiveRelativeBalancedCost (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (factor : ℝ) : Prop :=
  ∀ x, BalancedBinaryCost B x →
    (∀ flags, Satisfies flags (perfectCNF B) → 1 ≤ weightedScore x (point flags)) →
    (∀ flags, Satisfies flags (perfectCNF B) → F x ≤ factor * weightedScore x (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore x (point flags) ≤ F x

theorem ExactBalancedCost.positiveRelative {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (correct : ExactBalancedCost B F) {factor : ℝ} (one : 1 ≤ factor) :
    PositiveRelativeBalancedCost B F factor :=
  fun x legal _ => (correct.relative one) x legal

/-- A common gate polynomial and a board-dependent factor satisfying `cap`. -/
def PositiveBalancedMinPlusOptimizers (cap : ℕ → ℝ → Prop) (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s) (factor : ℝ),
      s ≤ p.eval B.card ∧ 1 ≤ factor ∧ cap B.card factor ∧
      PositiveRelativeBalancedCost B (fun x => C.eval x C.output) factor

theorem clique_fixed_size_of_balanced_positive_optimizers {cap : ℕ → ℝ → Prop} {p : Polynomial ℕ}
    (opt : PositiveBalancedMinPlusOptimizers cap p) (amp : Polynomial ℕ)
    (positive : ∀ n, 0 < amp.eval n)
    (beats : ∀ n T factor, cap T factor → T ≤ positiveRowBase.eval n*(amp.eval n)^2 →
      factor ≤ ((amp.eval n : ℕ) : ℝ)) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let R := positiveRowBase * amp^2
  refine ⟨2*R + optimizerGatePolynomial (12*p+12*X+40) R, ?_⟩
  intro n k
  let m := amp.eval n
  obtain ⟨D, prepare, enough, size, connected, girth, even, degree, possible, prep, legal,
    minPos, yes, no⟩ := exists_balanced_clique_positive_probe n k m (positive n)
  obtain ⟨s, C, factor, gates, _, factorCap, correct⟩ := opt D connected girth even degree possible
  have rows : D.card ≤ R.eval n := by
    simpa only [R, Polynomial.eval_mul, Polynomial.eval_pow, m] using size
  have factorLe := beats n D.card factor factorCap size
  obtain ⟨f, compiled, decides⟩ := cb_threshold_for_min_plus C p R
    (by simpa only [Fintype.card_coe] using rows) (by simpa only [Fintype.card_coe] using gates) m
    (by simpa only [Fintype.card_coe] using enough)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  refine Cb.congr (Cb.comp (prep.mono (Nat.mul_le_mul_left 2 rows)) compiled) ?_
  intro X
  rw [Bool.eq_iff_iff, decides]
  obtain ⟨upper, flags, valid, lower⟩ := correct _ (legal X) (minPos X)
  constructor
  · intro le
    cases rejected : cliqueDecision k X with
    | false =>
      have large := no X rejected flags valid
      exfalso
      linarith only [le, lower, large]
    | true => rfl
  · intro accepted
    obtain ⟨witness, fit, cost⟩ := yes X accepted
    have bound := upper witness fit
    rw [cost, mul_one] at bound
    exact bound.trans factorLe

theorem np_subset_pPoly_of_balanced_positive_optimizers {cap : ℕ → ℝ → Prop} {p : Polynomial ℕ}
    (opt : PositiveBalancedMinPlusOptimizers cap p) (amp : Polynomial ℕ)
    (positive : ∀ n, 0 < amp.eval n)
    (beats : ∀ n T factor, cap T factor → T ≤ positiveRowBase.eval n*(amp.eval n)^2 →
      factor ≤ ((amp.eval n : ℕ) : ℝ)) : NP ⊆ PPoly := by
  obtain ⟨b, slices⟩ := clique_fixed_size_of_balanced_positive_optimizers opt amp positive beats
  apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
  exact ksat3_in_PPoly_of_clique_slices slices rawEdgeSlice polynomial_rawEdgeSlice
    (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

private theorem positiveRowBase_eval_pos (n : ℕ) : 0 < positiveRowBase.eval n := by
  simp only [positiveRowBase, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_ofNat]
  positivity

/-- Even with only positive optima, factors up to `T^(a/b)` suffice for the
    complexity transfer whenever `a/b < 1/2`. The factor may depend on the board. -/
theorem np_subset_pPoly_iff_balanced_positive_min_plus_power {a b : ℕ} (slow : 2*a < b) :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ,
      PositiveBalancedMinPlusOptimizers (fun T factor => factor^b ≤ (T:ℝ)^a) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, gates, correct⟩ := exacts B connected girth even degree possible
    have pos := Finset.card_pos.mpr connected.1
    have cap : (1:ℝ)^b ≤ (B.card:ℝ)^a := by
      rw [one_pow]
      exact_mod_cast (Nat.succ_le_of_lt (Nat.pow_pos (n := a) pos))
    exact ⟨s, C, 1, gates, le_rfl, cap, correct.positiveRelative le_rfl⟩
  · rintro ⟨p, opt⟩
    let amp : Polynomial ℕ := positiveRowBase^a
    have positive (n : ℕ) : 0 < amp.eval n := by
      simpa only [amp, Polynomial.eval_pow] using Nat.pow_pos (n := a) (positiveRowBase_eval_pos n)
    apply np_subset_pPoly_of_balanced_positive_optimizers opt amp positive
    intro n T factor cap rows
    let m := amp.eval n
    have mEq : (positiveRowBase.eval n)^a = m := by simp [m, amp, Polynomial.eval_pow]
    have enough : T^a ≤ m^b := calc
      _ ≤ (positiveRowBase.eval n*m^2)^a := Nat.pow_le_pow_left rows _
      _ = (positiveRowBase.eval n)^a * m^(2*a) := by rw [mul_pow, ← pow_mul]
      _ = m^(2*a+1) := by rw [mEq, pow_succ, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (positive n) (by omega)
    have power : factor^b ≤ (m:ℝ)^b := cap.trans (by exact_mod_cast enough)
    exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg m) power

theorem np_subset_pPoly_iff_balanced_positive_min_plus_fixed (factor : ℝ) (one : 1 ≤ factor) :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ,
      PositiveBalancedMinPlusOptimizers (fun _ r => r = factor) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, gates, correct⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, factor, gates, one, rfl, correct.positiveRelative one⟩
  · rintro ⟨p, opt⟩
    obtain ⟨m, enough⟩ := exists_nat_ge factor
    have positive : 0 < m := by
      exact_mod_cast (lt_of_lt_of_le (zero_lt_one.trans_le one) enough)
    apply np_subset_pPoly_of_balanced_positive_optimizers opt (Polynomial.C m) (by simpa using positive)
    intro n T r equal _
    simpa only [equal, Polynomial.eval_C] using enough

theorem p_ne_np_of_no_balanced_positive_min_plus_power {a b : ℕ} (slow : 2*a < b)
    (absence : ∀ p : Polynomial ℕ,
      ¬ PositiveBalancedMinPlusOptimizers (fun T factor => factor^b ≤ (T:ℝ)^a) p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p, opt⟩ := (np_subset_pPoly_iff_balanced_positive_min_plus_power slow).mp small
  exact absence p opt

/-- On the positive promise a linear factor is achieved with one constant gate. -/
theorem balanced_positive_min_plus_linear_factor :
    PositiveBalancedMinPlusOptimizers (fun T factor => factor ≤ (T:ℝ)/2) 1 := by
  intro B connected _ even _ possible
  let q := B.card/2
  have size : 2*q = B.card := by
    obtain ⟨m, hm⟩ := even
    dsimp only [q]
    omega
  have positive : 0 < B.card := Finset.card_pos.mpr connected.1
  have qOne : 1 ≤ q := by omega
  have castSize : (2:ℝ)*(q:ℝ) = (B.card:ℝ) := by exact_mod_cast size
  let C : MinPlus.Circuit ↥B 1 := ⟨fun _ => .constant q, 0⟩
  refine ⟨1, C, (q:ℝ), by simp, by exact_mod_cast qOne, by linarith, ?_⟩
  intro x legal minimumPos
  obtain ⟨b, valid⟩ := possible
  have reads : C.eval x C.output = (q:ℝ) := by
    rw [MinPlus.Circuit.eval.eq_def]
  dsimp only
  rw [reads]
  refine ⟨fun flags fit => ?_, b, valid, weightedScore_le_half_row_count legal b⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (minimumPos flags fit) (Nat.cast_nonneg q)

end PEqualNP.ResolutionCover.RationalSimulation
