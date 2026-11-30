import BalancedCliqueZeroProbe
import BalancedMinPlusWideError
import MatchingMinPlusSeparation
import MinPlusBooleanZeroCompiler

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open BinaryWeights (cliqueDecision)
open ConnectedGap (BoardConnected)
open MatchingStarCNF (weightedScore_zeroCosts_eq_zero_iff)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial

theorem RelativeBalancedCost.zero_iff {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    {factor : ℝ} (relative : RelativeBalancedCost B F factor) (allowed : ↥B → Bool)
    (balanced : BalancedBinaryCost B (MinPlus.zeroCosts allowed)) :
    F (MinPlus.zeroCosts allowed) = 0 ↔ CoverInAllowed B allowed := by
  obtain ⟨upper, flags, cover, lower⟩ := relative _ balanced
  have nonneg : 0 ≤ weightedScore (MinPlus.zeroCosts allowed) (point flags) := by
    apply Finset.sum_nonneg
    intro t _
    cases a : allowed t <;> cases b : flags t <;> norm_num [MinPlus.zeroCosts, point, a, b]
  constructor
  · intro zero
    have value : weightedScore (MinPlus.zeroCosts allowed) (point flags) = 0 :=
      le_antisymm (lower.trans_eq zero) nonneg
    exact ⟨flags, cover, (weightedScore_zeroCosts_eq_zero_iff allowed flags).mp value⟩
  · rintro ⟨b, valid, permit⟩
    have cap := upper b valid
    rw [(weightedScore_zeroCosts_eq_zero_iff allowed b).mpr permit, mul_zero] at cap
    exact le_antisymm cap (nonneg.trans lower)

/-- Only the zero set of the optimum must be detected on the balanced layer. -/
def BalancedMinPlusZeroTests (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s), s ≤ p.eval B.card ∧
      ∀ allowed, BalancedBinaryCost B (MinPlus.zeroCosts allowed) →
        (C.eval (MinPlus.zeroCosts allowed) C.output = 0 ↔ CoverInAllowed B allowed)

theorem clique_fixed_size_of_balanced_min_plus_zero_tests {p : Polynomial ℕ}
    (opt : BalancedMinPlusZeroTests p) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  refine ⟨2*balancedZeroRows + optimizerGatePolynomial (12*p+40) balancedZeroRows, ?_⟩
  intro n k
  obtain ⟨D, prepare, rows, connected, girth, even, degree, possible, prep, legal, accepts⟩ :=
    exists_balanced_clique_zero_probe n k
  obtain ⟨s, C, budget, testZero⟩ := opt D connected girth even degree possible
  obtain ⟨f, compiled, decides⟩ := cb_zero_for_min_plus C p balancedZeroRows
    (by simpa only [Fintype.card_coe] using rows) (by simpa only [Fintype.card_coe] using budget)
  have result := Cb.congr (Cb.comp (prep.mono (Nat.mul_le_mul_left 2 rows)) compiled) (by
    intro X
    exact Bool.eq_iff_iff.mpr ((decides (prepare X)).trans
      ((testZero (prepare X) (legal X)).trans (accepts X).symm)))
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using result

theorem np_subset_pPoly_iff_balanced_min_plus_zero_tests :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, BalancedMinPlusZeroTests p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, budget, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, budget, (exactness.relative (le_rfl : (1 : ℝ) ≤ 1)).zero_iff⟩
  · rintro ⟨p, opt⟩
    obtain ⟨b, sliced⟩ := clique_fixed_size_of_balanced_min_plus_zero_tests opt
    apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
    exact ksat3_in_PPoly_of_clique_slices sliced rawEdgeSlice polynomial_rawEdgeSlice
      (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem np_subset_pPoly_iff_balanced_min_plus_relative (factor : ℝ) (one : 1 ≤ factor) :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, BalancedRelativeMinPlusOptimizers factor p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, budget, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, budget, exactness.relative one⟩
  · rintro ⟨p, opt⟩
    apply np_subset_pPoly_iff_balanced_min_plus_zero_tests.mpr
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, budget, relative⟩ := opt B connected girth even degree possible
    exact ⟨s, C, budget, relative.zero_iff⟩

/-- A different finite factor is allowed on every board. No uniform factor is needed. -/
theorem np_subset_pPoly_iff_balanced_min_plus_board_dependent_factor :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s) (factor : ℝ),
        s ≤ p.eval B.card ∧ 1 ≤ factor ∧ RelativeBalancedCost B (fun x => C.eval x C.output) factor := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, budget, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, 1, budget, le_rfl, exactness.relative le_rfl⟩
  · rintro ⟨p, opt⟩
    apply np_subset_pPoly_iff_balanced_min_plus_zero_tests.mpr
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, factor, budget, _, relative⟩ := opt B connected girth even degree possible
    exact ⟨s, C, budget, relative.zero_iff⟩

theorem p_ne_np_of_no_balanced_min_plus_zero_tests
    (absence : ∀ p : Polynomial ℕ, ¬ BalancedMinPlusZeroTests p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p, existsTest⟩ := np_subset_pPoly_iff_balanced_min_plus_zero_tests.mp small
  exact absence p existsTest

/-- A Boolean AND/OR circuit may give arbitrary answers off the balanced layer. -/
def BalancedMonotoneCoverTests (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ f : (Fin (Fintype.card ↥B) → Bool) → Prop,
      MinPlus.MonotoneDecides (p.eval B.card) f ∧
      ∀ X, let allowed := X ∘ Fintype.equivFin ↥B
        BalancedBinaryCost B (MinPlus.zeroCosts allowed) → (f X ↔ CoverInAllowed B allowed)

theorem balanced_monotone_cover_tests_of_min_plus {p : Polynomial ℕ}
    (tests : BalancedMinPlusZeroTests p) : BalancedMonotoneCoverTests p := by
  intro B connected girth even degree possible
  obtain ⟨s, C, budget, exactness⟩ := tests B connected girth even degree possible
  let f (X : Fin (Fintype.card ↥B) → Bool) :=
    C.eval (MinPlus.zeroCosts (X ∘ Fintype.equivFin ↥B)) C.output = 0
  have mono : MinPlus.MonotoneDecides s f :=
    MinPlus.monotone_decides_zero C (fun t => Sum.inr ((Fintype.equivFin ↥B) t))
  obtain ⟨A, ⟨arity, back, output, size⟩, basis, reads⟩ := mono
  refine ⟨f, ⟨A, ⟨arity, back, output, size.trans budget⟩, basis, reads⟩, ?_⟩
  intro X
  dsimp only [f]
  exact exactness _

theorem p_ne_np_of_no_balanced_monotone_cover_tests
    (absence : ∀ p : Polynomial ℕ, ¬ BalancedMonotoneCoverTests p) : P ≠ NP := by
  apply p_ne_np_of_no_balanced_min_plus_zero_tests
  intro p tests
  exact absence p (balanced_monotone_cover_tests_of_min_plus tests)

end PEqualNP.ResolutionCover.RationalSimulation
