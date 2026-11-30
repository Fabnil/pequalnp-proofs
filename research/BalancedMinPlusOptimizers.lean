import BalancedBinaryCost
import MaxPlusDeficitNormalization
import MinPlusMaxDual

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial
open scoped BigOperators

theorem exists_min_plus_of_exact_top {B : Finset Triple} {s : ℕ} (even : Even B.card)
    (C : ScaledMaxPlus.Circuit ↥B s) (shape : ScaledMaxPlus.SharedMinusUnit C)
    (exactness : ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0)
    (top : ScaledMaxPlus.eval C (fun _ => 2) C.output = 2 * ((B.image (fun t => t 0)).card : ℝ)) :
    ∃ (t : ℕ) (D : MinPlus.Circuit ↥B t), t ≤ 5 * s + 2 ∧
      D.BoundedConstants (B.image (fun t => t 0)).card ∧
      ExactBalancedCost B (fun x => D.eval x D.output) := by
  let q : ℕ := (B.image (fun t => t 0)).card
  let F (x : ↥B → ℝ) : ℝ := 2 * (q : ℝ) - ScaledMaxPlus.eval C (fun i => 2 - x i) C.output
  have minimum : ExactBalancedCost B F := by
    apply (exactBalancedCost_iff_approximatesBalanced_complement even F).mpr
    intro w legal
    have reads : 2 * (q : ℝ) - F (fun i => 2 - w i) = ScaledMaxPlus.eval C w C.output := by
      simp [F]
    simpa only [← reads] using exactness w legal
  obtain ⟨t, D, extra, constants, reads⟩ := ScaledMaxPlus.exists_bounded_minPlus_deficit C shape q
  refine ⟨t, D, extra, constants, ?_⟩
  intro x legal
  have nonneg : ∀ i, 0 ≤ x i := by
    intro i
    rcases legal.1 i with h | h <;> norm_num [h]
  have answer := reads x nonneg
  rw [top] at answer
  change D.eval x D.output = min (q : ℝ) (F x) at answer
  rw [min_eq_right (exactBalancedCost_le_cover_size minimum legal)] at answer
  simpa only [answer] using minimum x legal

theorem exists_boundedConstants_of_exactBalancedCost {B : Finset Triple} {s : ℕ}
    (C : MinPlus.Circuit ↥B s) (exactness : ExactBalancedCost B (fun x => C.eval x C.output)) :
    ∃ D : MinPlus.Circuit ↥B s, D.BoundedConstants (B.image (fun t => t 0)).card ∧
      ExactBalancedCost B (fun x => D.eval x D.output) := by
  obtain ⟨D, _, bounded, reads⟩ := MinPlus.exists_bounded_of_range C (B.image (fun t => t 0)).card
  refine ⟨D, bounded, ?_⟩
  intro x legal
  have nonneg : ∀ i, 0 ≤ x i := by
    intro i
    rcases legal.1 i with h | h <;> norm_num [h]
  have value := reads x nonneg (exactBalancedCost_le_cover_size exactness legal)
  simpa only [value] using exactness x legal

/-- One polynomial bounds the min-plus optimizer size on every admissible board.
    The circuit is required to be correct only on the balanced binary layer. -/
def BalancedMinPlusOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s), s ≤ p.eval B.card ∧
      ExactBalancedCost B (fun x => C.eval x C.output)

theorem np_subset_pPoly_iff_balanced_min_plus_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, BalancedMinPlusOptimizers p := by
  constructor
  · intro small
    obtain ⟨p, normalized⟩ := np_subset_pPoly_iff_diagonally_exact_balanced_optimizers.mp small
    refine ⟨5 * p + 2, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, budget, shape, exactness, diagonal⟩ := normalized B connected girth even degree possible
    obtain ⟨t, D, extra, _, reads⟩ :=
      exists_min_plus_of_exact_top even C shape exactness (diagonal 2 (by norm_num) le_rfl)
    refine ⟨t, D, ?_, reads⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  · rintro ⟨p, optimizers⟩
    apply np_subset_pPoly_iff_balanced_shared_minus_optimizers.mpr
    refine ⟨4 * p + 4 * X + 9, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, A, budget, exactnessA⟩ := optimizers B connected girth even degree possible
    obtain ⟨C, bounded, exactness⟩ := exists_boundedConstants_of_exactBalancedCost A exactnessA
    obtain ⟨t, D, extra, shape, reads⟩ := MinPlus.exists_shared_minus_dual C bounded
    refine ⟨t, D, 0, ?_, shape, by norm_num, ?_⟩
    · have size : (B.image (fun t => t 0)).card ≤ B.card := Finset.card_image_le
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · intro w legal
      dsimp only
      rw [reads w]
      exact (exactBalancedCost_iff_approximatesBalanced_complement even _).mp exactness w legal

theorem p_ne_np_of_no_balanced_min_plus_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ BalancedMinPlusOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p, optimizer⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
  exact absent p optimizer

end PEqualNP.ResolutionCover.RationalSimulation
