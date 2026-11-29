import CorrelationProjection

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

private def selected {n : Nat} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

private noncomputable def diagonal {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ i ∈ selected a, X (i,i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private noncomputable def entries {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ i ∈ selected a, ∑ j ∈ selected a, X (i,j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- The valid inequality indexed by the Boolean vector `a`. -/
noncomputable def slack {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Pair n → ℝ) 1 - (2 : ℝ) • (diagonal a).toAffineMap +
    (entries a).toAffineMap

private theorem slack_apply {n : Nat} (a : Fin n → Bool) (X : Pair n → ℝ) :
    slack a X = 1-2*(∑ i ∈ selected a, X (i,i)) + ∑ i ∈ selected a, ∑ j ∈ selected a, X (i,j) :=
  rfl

private theorem sum_selected {n : Nat} (a b : Fin n → Bool) :
    (∑ i ∈ selected a, point b i) =
      ((Finset.univ.filter (fun i => a i && b i)).card : ℝ) := by
  have filter_eq : (selected a).filter (fun i => b i = true) =
      Finset.univ.filter (fun i => a i && b i) := by
    ext i
    simp [selected]
  calc
    _ = ∑ _i ∈ (selected a).filter (fun i => b i = true), (1 : ℝ) := by
      simp [point]
    _ = _ := by simp [filter_eq]

theorem slack_vertex {n : Nat} (a b : Fin n → Bool) :
    slack a (correlationVertex b) =
      (((Finset.univ.filter (fun i => a i && b i)).card : ℝ)-1)^2 := by
  have hDiag : (∑ i ∈ selected a, correlationVertex b (i,i)) = ∑ i ∈ selected a, point b i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    cases hb : b i <;> simp [correlationVertex,point,hb]
  have hEntries : (∑ i ∈ selected a, ∑ j ∈ selected a, correlationVertex b (i,j)) =
      (∑ i ∈ selected a, point b i)*(∑ j ∈ selected a, point b j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [correlationVertex,Finset.mul_sum]
  rw [slack_apply,hDiag,hEntries,sum_selected]
  ring

theorem correlationVertex_mem {n : Nat} (b : Fin n → Bool) :
    correlationVertex b ∈ correlationPolytope n :=
  subset_convexHull ℝ _ ⟨b,rfl⟩

theorem slack_nonnegative {n : Nat} (a : Fin n → Bool) (X : Pair n → ℝ)
    (hX : X ∈ correlationPolytope n) : 0 ≤ slack a X := by
  have generators : Set.range (@correlationVertex n) ⊆ (slack a) ⁻¹' Set.Ici 0 := by
    rintro _ ⟨b,rfl⟩
    change 0 ≤ slack a (correlationVertex b)
    rw [slack_vertex]
    exact sq_nonneg _
  exact (convexHull_min generators ((convex_Ici (0 : ℝ)).affine_preimage (slack a))) hX

end PEqualNP.ResolutionCover.Polytope
