import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.QuadraticSpanFrame

/-- The rank-one feature span of a set containing the columns of an orthogonal
matrix contains the identity matrix. -/
theorem one_mem_span_vecMulVec_of_orthogonal_columns {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (S : Set (ι → K)) (G : Matrix ι ι K)
    (orthogonal : G * G.transpose = 1) (columns : ∀ j, (fun i => G i j) ∈ S) :
    (1 : Matrix ι ι K) ∈ Submodule.span K ((fun u => Matrix.vecMulVec u u) '' S) := by
  rw [← orthogonal]
  have expansion : G * G.transpose = ∑ j, Matrix.vecMulVec (fun i => G i j) (fun i => G i j) := by
    ext i k
    simp [Matrix.mul_apply, Matrix.vecMulVec]
  rw [expansion]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, columns j, rfl⟩

end PEqualNP.Research.QuadraticSpanFrame

#print axioms PEqualNP.Research.QuadraticSpanFrame.one_mem_span_vecMulVec_of_orthogonal_columns
