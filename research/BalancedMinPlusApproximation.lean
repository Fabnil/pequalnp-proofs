import BalancedMinPlusOptimizers

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial
open scoped BigOperators

/-- The output lies between the optimum minus `below` and the optimum plus `above`. -/
def ApproximatesBalancedCost (B : Finset Triple) (F : (↥B → ℝ) → ℝ)
    (below above : ℝ) : Prop :=
  ∀ x, BalancedBinaryCost B x →
    (∀ flags, Satisfies flags (perfectCNF B) → F x ≤ weightedScore x (point flags) + above) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore x (point flags) ≤ F x + below

theorem ExactBalancedCost.approximates {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactBalancedCost B F) {below above : ℝ}
    (belowNonneg : 0 ≤ below) (aboveNonneg : 0 ≤ above) :
    ApproximatesBalancedCost B F below above := by
  intro x legal
  obtain ⟨lower, flags, cover, value⟩ := exactness x legal
  refine ⟨fun b valid => (lower b valid).trans (le_add_of_nonneg_right aboveNonneg), flags, cover, ?_⟩
  rw [← value]
  exact le_add_of_nonneg_right belowNonneg

private theorem binaryCost_nonneg {B : Finset Triple} {x : ↥B → ℝ}
    (legal : BalancedBinaryCost B x) (i : ↥B) : 0 ≤ x i := by
  rcases legal.1 i with h | h <;> norm_num [h]

private theorem binaryCost_le_one {B : Finset Triple} {x : ↥B → ℝ}
    (legal : BalancedBinaryCost B x) (i : ↥B) : x i ≤ 1 := by
  rcases legal.1 i with h | h <;> norm_num [h]

theorem weightedScore_le_half_row_count {B : Finset Triple} {x : ↥B → ℝ}
    (legal : BalancedBinaryCost B x) (flags : ↥B → Bool) :
    weightedScore x (point flags) ≤ ((B.card / 2 : ℕ) : ℝ) := by
  rw [← legal.2, weightedScore]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show point flags i ≤ 1 by cases h : flags i <;> simp [point, h]) (binaryCost_nonneg legal i)

/-- Capping natural constants at the size of a cover preserves both error guarantees. -/
theorem capConstants_preserves_approxBalancedCost {B : Finset Triple} {s : ℕ}
    (C : MinPlus.Circuit ↥B s) {below above : ℝ} (belowNonneg : 0 ≤ below)
    (approx : ApproximatesBalancedCost B (fun x => C.eval x C.output) below above) :
    let D := C.capConstants (B.image (fun t => t 0)).card
    ApproximatesBalancedCost B (fun x => D.eval x D.output) below above := by
  let q := (B.image (fun t => t 0)).card
  let D := C.capConstants q
  change ApproximatesBalancedCost B (fun x => D.eval x D.output) below above
  intro x legal
  have bounds := MinPlus.capConstants_eval_bounds C q x (binaryCost_nonneg legal) C.output
  obtain ⟨upper, flags, cover, lower⟩ := approx x legal
  refine ⟨fun b valid => bounds.2.trans (upper b valid), flags, cover, ?_⟩
  have costCap : weightedScore x (point flags) ≤ (q : ℝ) :=
    weightedScore_le_cover_size x (binaryCost_le_one legal) cover
  have preserved : weightedScore x (point flags) - below ≤ D.eval x D.output :=
    (le_min ((sub_le_self _ belowNonneg).trans costCap) (sub_le_iff_le_add.mpr lower)).trans bounds.1
  exact sub_le_iff_le_add.mp preserved

/-- The complement changes an approximate minimum into an approximate maximum.
    The two sides of the error bound are exchanged. -/
theorem exists_shared_minus_of_approxBalancedCost {B : Finset Triple} {s : ℕ}
    (even : Even B.card) (C : MinPlus.Circuit ↥B s) {below above : ℝ}
    (belowNonneg : 0 ≤ below)
    (approx : ApproximatesBalancedCost B (fun x => C.eval x C.output) below above) :
    ∃ (t : ℕ) (A : ScaledMaxPlus.Circuit ↥B t),
      t ≤ 4 * s + 4 * (B.image (fun t => t 0)).card + 9 ∧ ScaledMaxPlus.SharedMinusUnit A ∧
      ∀ w, BalancedInput B w →
        (∀ flags, Satisfies flags (perfectCNF B) →
          weightedScore w (point flags) ≤ ScaledMaxPlus.eval A w A.output + above) ∧
        ∃ flags, Satisfies flags (perfectCNF B) ∧
          ScaledMaxPlus.eval A w A.output ≤ weightedScore w (point flags) + below := by
  let q := (B.image (fun t => t 0)).card
  let D := C.capConstants q
  have capped := capConstants_preserves_approxBalancedCost C belowNonneg approx
  obtain ⟨t, A, cap, shape, reads⟩ := MinPlus.exists_shared_minus_dual D (C.capConstants_bounded q)
  refine ⟨t, A, cap, shape, ?_⟩
  intro w legal
  let x : ↥B → ℝ := fun i => 2 - w i
  have double : (fun i => 2 - x i) = w := by ext i; simp [x]
  have balanced := (balancedInput_complement_iff even x).mp (double ▸ legal)
  obtain ⟨upper, flags, cover, lower⟩ := capped x balanced
  change weightedScore x (point flags) ≤ D.eval x D.output + below at lower
  refine ⟨fun b valid => ?_, flags, cover, ?_⟩
  · have relation := weightedScore_binary_complement x valid
    rw [double] at relation
    have bound := upper b valid
    change D.eval x D.output ≤ weightedScore x (point b) + above at bound
    rw [reads w]
    change _ ≤ 2 * (q : ℝ) - D.eval x D.output + above
    linarith only [relation, bound]
  · have relation := weightedScore_binary_complement x cover
    rw [double] at relation
    rw [reads w]
    change 2 * (q : ℝ) - D.eval x D.output ≤ _
    linarith only [relation, lower]

/-- Standard one-sided relative approximation to a nonnegative minimum. -/
def RelativeBalancedCost (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (factor : ℝ) : Prop :=
  ∀ x, BalancedBinaryCost B x →
    (∀ flags, Satisfies flags (perfectCNF B) → F x ≤ factor * weightedScore x (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore x (point flags) ≤ F x

theorem RelativeBalancedCost.approximates {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    {factor : ℝ} (factorGe : 1 ≤ factor) (relative : RelativeBalancedCost B F factor) :
    ApproximatesBalancedCost B F 0 ((factor - 1) * ((B.card / 2 : ℕ) : ℝ)) := by
  intro x legal
  obtain ⟨upper, flags, cover, lower⟩ := relative x legal
  refine ⟨fun b valid => ?_, flags, cover, by simpa only [add_zero] using lower⟩
  calc
    _ ≤ factor * weightedScore x (point b) := upper b valid
    _ = weightedScore x (point b) + (factor - 1) * weightedScore x (point b) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (weightedScore_le_half_row_count legal b)
      (sub_nonneg.mpr factorGe))

theorem ExactBalancedCost.relative {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactBalancedCost B F) {factor : ℝ} (factorGe : 1 ≤ factor) :
    RelativeBalancedCost B F factor := by
  intro x legal
  obtain ⟨upper, flags, cover, value⟩ := exactness x legal
  refine ⟨fun b valid => (upper b valid).trans ?_, flags, cover, value.ge⟩
  have nonneg : 0 ≤ weightedScore x (point b) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (binaryCost_nonneg legal i) (by cases h : b i <;> simp [point, h])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right factorGe nonneg

def BalancedMinPlusApproximateOptimizers (below above : ℕ → ℝ) (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s), s ≤ p.eval B.card ∧
      ApproximatesBalancedCost B (fun x => C.eval x C.output) (below B.card) (above B.card)

theorem np_subset_pPoly_iff_balanced_min_plus_error_1024 :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ,
      BalancedMinPlusApproximateOptimizers (fun T => (T : ℝ) / 1024) (fun T => (T : ℝ) / 1024) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, cap, exactness.approximates (by positivity) (by positivity)⟩
  · rintro ⟨p, optimizes⟩
    apply np_subset_pPoly_iff_balanced_shared_minus_optimizers.mpr
    refine ⟨4 * p + 4 * X + 9, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, approx⟩ := optimizes B connected girth even degree possible
    obtain ⟨t, A, extra, shape, correct⟩ :=
      exists_shared_minus_of_approxBalancedCost even C (by positivity) approx
    refine ⟨t, A, (B.card : ℝ) / 1024, ?_, shape, by linarith, correct⟩
    have rank : (B.image (fun t => t 0)).card ≤ B.card := Finset.card_image_le
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end PEqualNP.ResolutionCover.RationalSimulation
