import SlopeDistance
import WeightedCostGeometry

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open Polytope (weightedScore selectedCoordinates point matchingPolytope l1Distance)
open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- The output differs from the best perfect matching by at most the common
additive error at every ternary input. The upper bound has an attained witness. -/
def ApproximatesTernaryOptimization (B : Finset Triple) (C : Circuit ↥B s) (ε : ℝ) : Prop :=
  ∀ w, IsTernary w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b) + ε

theorem ApproximatesTernaryOptimization.upper {B : Finset Triple} {C : Circuit ↥B s} {ε : ℝ}
    (approx : ApproximatesTernaryOptimization B C ε) (w : ↥B → ℝ) (hw : IsTernary w)
    (cap : ℝ) (upper : ∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ cap) :
    eval C w C.output ≤ cap + ε := by
  obtain ⟨b, hb, bound⟩ := (approx w hw).2
  exact bound.trans (add_le_add (upper b hb) le_rfl)

private theorem point_isTernary (b : V → Bool) : IsTernary (point b) := by
  intro i
  cases h : b i <;> simp [point, h]

private theorem twice_point_isTernary (b : V → Bool) : IsTernary ((2 : ℝ) • point b) := by
  intro i
  cases h : b i <;> norm_num [point, h]

private theorem point_selected [Fintype V] [DecidableEq V] (b : V → Bool) :
    point (fun i => decide (i ∈ selectedCoordinates b)) = point b := by
  funext i
  cases h : b i <;> simp [point, selectedCoordinates, h]

private theorem point_matches (B : Finset Triple) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) : point b ∈ matchingPolytope B :=
  subset_convexHull ℝ _ ⟨b, hb, rfl⟩

/-- A flow that attains the circuit value on a matching mask has a slope
within 8ε of the matching indicator. Its affine value at all ones is high. -/
theorem approximate_flow_near_matching (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) (C : Circuit ↥B s) (ε : ℝ)
    (approx : ApproximatesTernaryOptimization B C ε) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) :
    ∃ z : Flow s, Feasible C C.output z ∧
      (k : ℝ)-ε ≤ affineEval (fun _ => 1) (flowPoint C z) ∧
      l1Distance (fun i => flowPoint C z (some i)) (point b) ≤ 8*ε := by
  classical
  have card : (selectedCoordinates b).card = k :=
    (card_selected_eq_of_perfect B b hb).trans bank
  have selfScore : weightedScore (point b) (point b) = (k : ℝ) := by
    rw [← point_selected b]
    have hits : (selectedCoordinates b) ⊆ selectedCoordinates b := Finset.Subset.rfl
    simpa only [point_selected b, card] using
      Polytope.weightedScore_submask_eq (selectedCoordinates b) b hits
  obtain ⟨z, feasible, attains⟩ := flow_attains C C.output (point b)
  let p := flowPoint C z
  let q : ↥B → ℝ := fun i => p (some i)
  have nonnegative (i : ↥B) : 0 ≤ q i := flow_slopes_nonneg C C.output z feasible i
  have low : (k : ℝ)-ε ≤ p none + weightedScore (point b) q := by
    have witness := (approx (point b) (point_isTernary b)).1 b hb
    rw [selfScore, ← attains] at witness
    change (k : ℝ) ≤ p none + weightedScore (point b) q + ε at witness
    linarith
  have zeroUpper : eval C (fun _ => 0) C.output ≤ 0 + ε := by
    apply approx.upper _ (fun _ => Or.inl rfl)
    intro d _
    simp [weightedScore]
  have offsetUpper : p none ≤ ε := by
    have value := (flow_sound C C.output z feasible (fun _ => 0)).trans zeroUpper
    simpa [affineEval, weightedScore, p] using value
  have twiceUpper : eval C ((2 : ℝ) • point b) C.output ≤ (2 : ℝ)*k + ε := by
    apply approx.upper _ (twice_point_isTernary b)
    intro d _
    rw [weightedScore_scale, ← point_selected b]
    have cap := Polytope.weightedScore_submask_le (selectedCoordinates b) d
    rw [card] at cap
    exact mul_le_mul_of_nonneg_left cap (by norm_num)
  have twice : p none + 2*weightedScore (point b) q ≤ 2*(k : ℝ)+ε := by
    have value := (flow_sound C C.output z feasible ((2 : ℝ) • point b)).trans twiceUpper
    simpa only [affineEval, weightedScore_scale, p, q] using value
  have offsetLower : -3*ε ≤ p none := by linarith
  have onesUpper : eval C (fun _ => 1) C.output ≤ (k : ℝ)+ε := by
    apply approx.upper _ (fun _ => Or.inr (Or.inl rfl))
    intro d hd
    rw [Polytope.matching_total B _ (point_matches B d hd), bank]
  have total : (∑ i, q i) ≤ ((selectedCoordinates b).card : ℝ)+4*ε := by
    have value := (flow_sound C C.output z feasible (fun _ => 1)).trans onesUpper
    change p none + weightedScore (fun _ => 1) q ≤ (k : ℝ) + ε at value
    simp only [weightedScore, one_mul] at value
    rw [card]
    linarith
  have subsets (R : Finset ↥B) (inside : R ⊆ selectedCoordinates b) :
      (R.card : ℝ)-2*ε ≤ ∑ i ∈ R, q i := by
    let keep := selectedCoordinates b \ R
    let w := point (fun i => decide (i ∈ keep))
    have upper := approx.upper w (point_isTernary _) (keep.card : ℝ)
      (fun d _ => Polytope.weightedScore_submask_le keep d)
    have value := (flow_sound C C.output z feasible w).trans upper
    change p none + weightedScore w q ≤ (keep.card : ℝ) + ε at value
    rw [show w = point (fun i => decide (i ∈ keep)) from rfl, Polytope.weightedScore_submask] at value
    have partition : (∑ i ∈ keep, q i) + (∑ i ∈ R, q i) = ∑ i ∈ selectedCoordinates b, q i :=
      Finset.sum_sdiff inside
    have sizes : (keep.card : ℝ) + (R.card : ℝ) = (k : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card inside).trans card
    rw [weightedScore_mask, Polytope.maskedScore] at low
    linarith
  refine ⟨z, feasible, ?_, Polytope.l1Distance_le_of_submask_bounds q b ε nonnegative total subsets⟩
  have subsetMass : (∑ i ∈ selectedCoordinates b, q i) ≤ ∑ i, q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonnegative i)
  change (k : ℝ)-ε ≤ p none + weightedScore (fun _ => 1) q
  simp only [weightedScore, one_mul]
  rw [weightedScore_mask, Polytope.maskedScore] at low
  linarith

end PEqualNP.ResolutionCover.ScaledMaxPlus
