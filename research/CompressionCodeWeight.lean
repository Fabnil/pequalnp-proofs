import Mathlib

namespace CompressionCodeWeight

open scoped BigOperators

variable {F I J : Type*} [Field F] [DecidableEq F] [Fintype I] [Fintype J]

/-- Hamming weight of a vector. -/
def vectorWeight {K : Type*} [Fintype K] (v : K → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Hamming weight of a matrix. -/
def matrixWeight (M : Matrix I J F) : ℕ :=
  ∑ i, vectorWeight (M i)

/-- The distance of a product code is bounded below by the product of
the component distance bounds. -/
theorem weight_bound (M : Matrix I J F) (dRow dCol : ℕ) (hM : M ≠ 0)
    (hRow : ∀ i, M i ≠ 0 → dRow ≤ vectorWeight (M i))
    (hCol : ∀ j, (fun i => M i j) ≠ 0 → dCol ≤ vectorWeight (fun i => M i j)) :
    dCol * dRow ≤ matrixWeight M := by
  classical
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra h
    apply hM
    ext i j
    exact not_not.mp fun hij => h ⟨i, j, hij⟩
  obtain ⟨i, j, hij⟩ := hex
  have hne : (fun i => M i j) ≠ 0 := fun eq => hij (congrFun eq i)
  let S := Finset.univ.filter fun i => M i j ≠ 0
  calc
    dCol * dRow ≤ S.card * dRow := Nat.mul_le_mul_right dRow (hCol j hne)
    _ = ∑ _i ∈ S, dRow := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, vectorWeight (M i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hRow i fun eq => (Finset.mem_filter.mp hi).2 (congrFun eq j)
    _ ≤ matrixWeight M := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The outer product attains the product of the two vector weights. -/
theorem weight_outer_product (u : I → F) (v : J → F) :
    matrixWeight (Matrix.of fun i j => u i * v j) =
      vectorWeight u * vectorWeight v := by
  classical
  have h : ∀ i, vectorWeight (fun j => u i * v j) =
      if u i ≠ 0 then vectorWeight v else 0 := by
    intro i
    by_cases hi : u i = 0
    · simp [vectorWeight, hi]
    · simp [vectorWeight, hi]
  change (∑ i, vectorWeight (fun j => u i * v j)) = _
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [vectorWeight]

end CompressionCodeWeight

#print axioms CompressionCodeWeight.weight_bound
#print axioms CompressionCodeWeight.weight_outer_product
