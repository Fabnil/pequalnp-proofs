import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open scoped BigOperators Matrix

/-- An inconsistent linear system over a field has a row combination
with zero left side and right side one. -/
theorem no_solution_iff {K I V : Type*} [Field K] [Fintype I] [Fintype V]
    (A : I → V → K) (b : I → K) :
    (¬ ∃ x : V → K, ∀ i, (∑ v, A i v * x v) = b i) ↔
      ∃ y : I → K, (∀ v, (∑ i, y i * A i v) = 0) ∧ (∑ i, y i * b i) = 1 := by
  classical
  let M : Matrix I V K := A
  let T := Matrix.mulVecLin M
  constructor
  · intro inconsistent
    have outside : b ∉ LinearMap.range T := by
      rintro ⟨x, hx⟩
      exact inconsistent ⟨x, fun i => congrFun hx i⟩
    obtain ⟨g, zeroOn, last⟩ :=
      LinearMap.exists_extend_of_notMem (0 : LinearMap.range T →ₗ[K] K) outside 1
    let e := Pi.basisFun K I
    let y (i : I) := g (e i)
    have eval (z : I → K) : g z = ∑ i, y i * z i := by
      have expansion : (∑ i, z i • e i) = z := by
        simpa only [e, Pi.basisFun_repr] using e.sum_repr z
      calc
        g z = g (∑ i, z i • e i) := congrArg (fun w => g w) expansion.symm
        _ = ∑ i, y i * z i := by simp [y, mul_comm]
    refine ⟨y, fun v => ?_, (eval b).symm.trans last⟩
    let u : V → K := Pi.single v 1
    have tu : T u = fun i => A i v := by
      change M *ᵥ Pi.single v 1 = fun i => A i v
      rw [Matrix.mulVec_single_one]
      rfl
    have zero : g (T u) = 0 := by
      let r : LinearMap.range T := ⟨T u, ⟨u, rfl⟩⟩
      exact congrArg (fun h => h r) zeroOn
    rw [tu, eval] at zero
    exact zero
  · rintro ⟨y, rows, last⟩ ⟨x, valid⟩
    have rhs : M *ᵥ x = b := funext valid
    have lhs : y ᵥ* M = 0 := funext rows
    exact one_ne_zero (calc
      (1 : K) = y ⬝ᵥ b := last.symm
      _ = (y ᵥ* M) ⬝ᵥ x := by rw [← rhs, Matrix.dotProduct_mulVec]
      _ = 0 := by rw [lhs]; exact zero_dotProduct x)

end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
