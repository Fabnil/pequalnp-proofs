import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open scoped BigOperators

variable {V : Type}

theorem LinearFormulation.convex {P : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) : Convex ℝ P := by
  rw [← E.projects]
  apply Convex.affine_image
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change (∀ i, E.le i x ≤ 0) ∧ (∀ j, E.eq j x = 0) at hx
  change (∀ i, E.le i y ≤ 0) ∧ (∀ j, E.eq j y = 0) at hy
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [(E.le i).apply_lineMap, AffineMap.lineMap_apply_ring]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hx.1 i))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (hy.1 i))
  · rw [(E.eq j).apply_lineMap, AffineMap.lineMap_apply_ring, hx.2 j, hy.2 j]
    simp

def selectedCoordinates [Fintype V] (b : V → Bool) : Finset V :=
  Finset.univ.filter fun i => b i = true

noncomputable def maskedScore [Fintype V] (b : V → Bool) (x : V → ℝ) : ℝ :=
  ∑ i ∈ selectedCoordinates b, x i

/-- The weight and score bounds force each selected coordinate to one and each other
coordinate to zero. -/
theorem eq_point_of_sum_score [Fintype V] (b : V → Bool) (x : V → ℝ)
    (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : (∑ i, x i) ≤ ((selectedCoordinates b).card : ℝ))
    (score : ((selectedCoordinates b).card : ℝ) ≤ maskedScore b x) : x = point b := by
  let rest : Finset V := Finset.univ.filter fun i => ¬ b i = true
  have split : maskedScore b x + (∑ i ∈ rest, x i) = ∑ i, x i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i = true) x
  have rest_nonneg : 0 ≤ ∑ i ∈ rest, x i := Finset.sum_nonneg fun i _ => (bounds i).1
  have rest_zero : (∑ i ∈ rest, x i) = 0 := by linarith
  have deficit_nonneg : ∀ i ∈ selectedCoordinates b, 0 ≤ 1 - x i :=
    fun i _ => sub_nonneg.mpr (bounds i).2
  have deficit_eq : (∑ i ∈ selectedCoordinates b, (1 - x i)) =
      ((selectedCoordinates b).card : ℝ) - maskedScore b x := by
    simp [Finset.sum_sub_distrib, maskedScore]
  have deficit_zero : (∑ i ∈ selectedCoordinates b, (1 - x i)) = 0 := by
    have nonneg := Finset.sum_nonneg deficit_nonneg
    linarith
  funext i
  by_cases hi : b i = true
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg deficit_nonneg).mp deficit_zero i
      (by simp [selectedCoordinates, hi])
    simpa [point, hi] using (show x i = 1 by linarith)
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (bounds j).1)).mp rest_zero i
      (by simp [rest, hi])
    simpa [point, hi] using hz

theorem point_mem_of_score [Fintype V] {P : Set (V → ℝ)} {b : V → Bool}
    {x : V → ℝ} (hx : x ∈ P) (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : (∑ i, x i) ≤ ((selectedCoordinates b).card : ℝ))
    (score : ((selectedCoordinates b).card : ℝ) ≤ maskedScore b x) : point b ∈ P :=
  eq_point_of_sum_score b x bounds total score ▸ hx

/-- A convex relaxation containing a score witness for every feasible Boolean assignment
contains their entire convex hull. -/
theorem convexHull_points_subset_of_score [Fintype V] {P : Set (V → ℝ)}
    (convex : Convex ℝ P) (S : Set (V → Bool)) (k : Nat)
    (bounds : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : ∀ x ∈ P, (∑ i, x i) ≤ (k : ℝ))
    (card : ∀ b ∈ S, (selectedCoordinates b).card = k)
    (attain : ∀ b ∈ S, ∃ x ∈ P, (k : ℝ) ≤ maskedScore b x) :
    convexHull ℝ (point '' S) ⊆ P := by
  apply convexHull_min _ convex
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨x, hx, hscore⟩ := attain b hb
  apply point_mem_of_score hx (bounds x hx)
  · simpa only [card b hb] using total x hx
  · simpa only [card b hb] using hscore

theorem satPolytope_subset_of_score [Fintype V] {P : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) (F : Set (Clause V)) (k : Nat)
    (bounds : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : ∀ x ∈ P, (∑ i, x i) ≤ (k : ℝ))
    (card : ∀ b, Satisfies b F → (selectedCoordinates b).card = k)
    (attain : ∀ b, Satisfies b F → ∃ x ∈ P, (k : ℝ) ≤ maskedScore b x) :
    satPolytope F ⊆ P :=
  convexHull_points_subset_of_score E.convex {b | Satisfies b F} k bounds total card attain

end PEqualNP.ResolutionCover.Polytope
