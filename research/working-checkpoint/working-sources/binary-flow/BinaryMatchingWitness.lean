import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open Polytope (weightedScore selectedCoordinates point matchingPolytope l1Distance)
open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- Additive approximation to maximum weight perfect matchings on binary costs. -/
def ApproximatesBinaryOptimization (B : Finset Triple) (C : Circuit ↥B s) (ε : ℝ) : Prop :=
  ∀ w, (∀ i, w i = 0 ∨ w i = 1) →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b) + ε

theorem ApproximatesBinaryOptimization.upper {B : Finset Triple} {C : Circuit ↥B s} {ε : ℝ}
    (approx : ApproximatesBinaryOptimization B C ε) (w : ↥B → ℝ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) (cap : ℝ)
    (upper : ∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ cap) :
    eval C w C.output ≤ cap + ε := by
  obtain ⟨b, hb, bound⟩ := (approx w hw).2
  exact bound.trans (add_le_add (upper b hb) le_rfl)

/-- On every perfect matching mask some optimal flow has intercept at least −γ. -/
def BoundedInterceptWitnesses (B : Finset Triple) (C : Circuit ↥B s) (γ : ℝ) : Prop :=
  ∀ b, Satisfies b (perfectCNF B) → ∃ z : Flow s, Feasible C C.output z ∧
    affineEval (point b) (flowPoint C z) = eval C (point b) C.output ∧ -γ ≤ flowPoint C z none

theorem boundedInterceptWitnesses_of_nonneg_constants (B : Finset Triple) (C : Circuit ↥B s)
    (nonneg : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0 ≤ c) :
    BoundedInterceptWitnesses B C 0 := by
  classical
  intro b _
  obtain ⟨z, hz, value⟩ := flow_attains C C.output (point b)
  refine ⟨z, hz, value, ?_⟩
  simp only [neg_zero, flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C C.output z hz g).1 ?_
  cases gate : C.gates g with
  | constant c => simpa [Circuit.leafVector, gate] using nonneg g c gate
  | input i => simp [Circuit.leafVector, gate]
  | maximum l r => simp [Circuit.leafVector, gate]
  | add l r => simp [Circuit.leafVector, gate]
  | scale c hc l => simp [Circuit.leafVector, gate]

private theorem point_isBinary (b : V → Bool) (i : V) : point b i = 0 ∨ point b i = 1 := by
  cases h : b i <;> simp [point, h]

private theorem point_selected_binary [Fintype V] [DecidableEq V] (b : V → Bool) :
    point (fun i => decide (i ∈ selectedCoordinates b)) = point b := by
  funext i
  cases h : b i <;> simp [point, selectedCoordinates, h]

/-- Binary tests suffice to control the whole submask deficit and, with the
intercept bound, the total slope mass of an attaining flow. -/
theorem binary_flow_near_matching (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) (C : Circuit ↥B s) (ε γ : ℝ)
    (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (approx : ApproximatesBinaryOptimization B C ε) (witnesses : BoundedInterceptWitnesses B C γ)
    (b : ↥B → Bool) (hb : Satisfies b (perfectCNF B)) :
    ∃ z : Flow s, Feasible C C.output z ∧ -γ ≤ flowPoint C z none ∧
      l1Distance (fun i => flowPoint C z (some i)) (point b) ≤ 8*ε+2*γ := by
  classical
  have card : (selectedCoordinates b).card = k :=
    (card_selected_eq_of_perfect B b hb).trans bank
  have selfScore : weightedScore (point b) (point b) = (k : ℝ) := by
    rw [← point_selected_binary b]
    have hits : (selectedCoordinates b) ⊆ selectedCoordinates b := Finset.Subset.rfl
    simpa only [point_selected_binary b, card] using
      Polytope.weightedScore_submask_eq (selectedCoordinates b) b hits
  obtain ⟨z, feasible, attains, bias⟩ := witnesses b hb
  let p := flowPoint C z
  let q : ↥B → ℝ := fun i => p (some i)
  have nonnegative (i : ↥B) : 0 ≤ q i := flow_slopes_nonneg C C.output z feasible i
  have low : (k : ℝ)-ε ≤ p none + weightedScore (point b) q := by
    have witness := (approx (point b) (point_isBinary b)).1 b hb
    rw [selfScore, ← attains] at witness
    change (k : ℝ) ≤ p none + weightedScore (point b) q + ε at witness
    linarith
  have onesUpper : eval C (fun _ => 1) C.output ≤ (k : ℝ)+ε := by
    apply approx.upper _ (fun _ => Or.inr rfl)
    intro d hd
    have matchPoint : point d ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨d, hd, rfl⟩
    rw [Polytope.matching_total B _ matchPoint, bank]
  let δ := ε+γ/4
  have total : (∑ i, q i) ≤ ((selectedCoordinates b).card : ℝ)+4*δ := by
    have value := (flow_sound C C.output z feasible (fun _ => 1)).trans onesUpper
    change p none + weightedScore (fun _ => 1) q ≤ (k : ℝ) + ε at value
    simp only [weightedScore, one_mul] at value
    change -γ ≤ p none at bias
    rw [card]
    dsimp only [δ]
    linarith
  have subsets (R : Finset ↥B) (inside : R ⊆ selectedCoordinates b) :
      (R.card : ℝ)-2*δ ≤ ∑ i ∈ R, q i := by
    let keep := selectedCoordinates b \ R
    let w := point (fun i => decide (i ∈ keep))
    have upper := approx.upper w (point_isBinary _) (keep.card : ℝ)
      (fun d _ => Polytope.weightedScore_submask_le keep d)
    have value := (flow_sound C C.output z feasible w).trans upper
    change p none + weightedScore w q ≤ (keep.card : ℝ) + ε at value
    rw [show w = point (fun i => decide (i ∈ keep)) from rfl, Polytope.weightedScore_submask] at value
    have partition : (∑ i ∈ keep, q i) + (∑ i ∈ R, q i) = ∑ i ∈ selectedCoordinates b, q i :=
      Finset.sum_sdiff inside
    have sizes : (keep.card : ℝ) + (R.card : ℝ) = (k : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card inside).trans card
    rw [weightedScore_mask, Polytope.maskedScore] at low
    dsimp only [δ]
    linarith
  refine ⟨z, feasible, bias, ?_⟩
  have near := Polytope.l1Distance_le_of_submask_bounds q b δ nonnegative total subsets
  change l1Distance q (point b) ≤ 8*ε+2*γ
  dsimp only [δ] at near
  linarith

end PEqualNP.ResolutionCover.ScaledMaxPlus
