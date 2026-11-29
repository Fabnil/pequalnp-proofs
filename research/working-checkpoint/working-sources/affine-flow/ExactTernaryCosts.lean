import TernaryCircuitBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (weightedScore ternaryWeight TernaryUpper matchingPolytope point)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

def IsTernary (w : V → ℝ) : Prop := ∀ i, w i = 0 ∨ w i = 1 ∨ w i = 2

/-- On every ternary input the output is the attained maximum over perfect matchings. -/
def ExactTernaryOptimization (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  ∀ w, IsTernary w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output = weightedScore w (point b)

private theorem point_ternary (b : V → Bool) : IsTernary (point b) := by
  intro i
  cases h : b i <;> simp [point, h]

private theorem double_point_ternary (b : V → Bool) : IsTernary ((2 : ℝ) • point b) := by
  intro i
  cases h : b i <;> norm_num [point, h]

private theorem coordinateWeight_ternary (i : V) : IsTernary (coordinateWeight i) := by
  classical
  intro j
  by_cases same : j = i <;> simp [coordinateWeight, same]

private theorem weightedScore_point_self [Fintype V] (b : V → Bool) :
    weightedScore (point b) (point b) = weightedScore (fun _ => 1) (point b) := by
  unfold weightedScore
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [point, h]

private theorem weightedScore_point_le [Fintype V] (b d : V → Bool) :
    weightedScore (point b) (point d) ≤ weightedScore (fun _ => 1) (point d) := by
  unfold weightedScore
  refine Finset.sum_le_sum fun i _ => ?_
  cases hb : b i <;> cases hd : d i <;> norm_num [point, hb, hd]

private theorem point_in_matching (B : Finset Triple) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) : point b ∈ matchingPolytope B :=
  subset_convexHull ℝ _ ⟨b, hb, rfl⟩

theorem exact_ternary_implies_checks (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (bank : (B.image (fun t => t 0)).card = k)
    (upperMatching : TernaryUpper tap (k : ℝ) (matchingPolytope B))
    (C : Circuit ↥B s) (correct : ExactTernaryOptimization B C) :
    TernaryMatchingChecks B k tap C := by
  have total (b : ↥B → Bool) (hb : Satisfies b (perfectCNF B)) :
      weightedScore (fun _ => 1) (point b) = (k : ℝ) := by
    rw [Polytope.matching_total B _ (point_in_matching B b hb), bank]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, _, exactValue⟩ := (correct (fun _ => 0) (fun _ => Or.inl rfl)).2
    simp [exactValue, weightedScore]
  · intro i
    obtain ⟨b, _, exactValue⟩ := (correct (coordinateWeight i) (coordinateWeight_ternary i)).2
    rw [exactValue, weightedScore_coordinateWeight]
    cases h : b i <;> norm_num [point, h]
  · obtain ⟨b, valid, exactValue⟩ := (correct (fun _ => 1) (fun _ => Or.inr (Or.inl rfl))).2
    rw [exactValue, total b valid]
  · intro b valid
    constructor
    · have lower := (correct (point b) (point_ternary b)).1 b valid
      rwa [weightedScore_point_self, total b valid] at lower
    · obtain ⟨d, hd, exactValue⟩ :=
        (correct ((2 : ℝ) • point b) (double_point_ternary b)).2
      rw [exactValue, weightedScore_scale]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (weightedScore_point_le b d).trans_eq (total d hd)
  · intro a
    obtain ⟨b, valid, exactValue⟩ :=
      (correct (ternaryWeight tap a) (Polytope.ternaryWeight_values tap a)).2
    rw [exactValue]
    exact upperMatching a _ (point_in_matching B b valid) (total b valid)

/-- Sparse perfect 3DM requires exponentially many maximum gates even for
signed constants and arbitrary positive scales. The input tests are ternary. -/
theorem matching_ternary_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), (TernaryMatchingChecks B k tap C ∨ ExactTernaryOptimization B C) →
        (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B, k, tap, minCard, maxCard, girth, kpos, parts, degree, feasible, upper, _, hard⟩ :=
    Polytope.matching_ternary_relaxation_lower_bound n h nPos hTwo
  refine ⟨B, k, tap, minCard, maxCard, girth, kpos, parts, degree, feasible, ?_⟩
  intro s C assumption
  have checks := assumption.elim id (exact_ternary_implies_checks B k tap (parts 0) upper C)
  obtain ⟨P, ⟨E⟩, masks, caps⟩ := ternary_checks_relaxation B k tap C checks
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hard (2*C.maximumGates.card) P E (Or.inr masks) caps

/-- At logarithmic incidence girth the exponent has order at least the cube
root of the number of triples. -/
theorem matching_ternary_maximum_growing_girth (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (tap : Pair (2^h) ↪ ↥B),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), (TernaryMatchingChecks B k tap C ∨ ExactTernaryOptimization B C) →
        (3/2 : ℝ)^(2^h) ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, sat, hard⟩ :=
    matching_ternary_maximum_lower_bound n h npos hTwo
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, tap, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, hard⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
