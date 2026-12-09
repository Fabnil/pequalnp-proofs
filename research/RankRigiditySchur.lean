import Mathlib

namespace RankRigidityPivotBudget

open Matrix

variable {F A B I : Type*} [Field F] [Fintype B] [Fintype I]

private theorem rank_diagonal_blocks (H : Matrix A B F) (D : Matrix I I F) :
    (fromBlocks H 0 0 D).rank = H.rank + D.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow A I F F
  have hRange : Submodule.map e.toLinearMap (fromBlocks H 0 0 D).mulVecLin.range =
      (H.mulVecLin.prodMap D.mulVecLin).range := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨(y ∘ Sum.inl, y ∘ Sum.inr), ?_⟩
      apply Prod.ext <;> ext i <;> simp [e, Matrix.fromBlocks_mulVec]
    · rintro ⟨⟨y, z⟩, rfl⟩
      refine ⟨(fromBlocks H 0 0 D).mulVecLin (Sum.elim y z), ⟨_, rfl⟩, ?_⟩
      apply Prod.ext <;> ext i <;> simp [e, Matrix.fromBlocks_mulVec]
  rw [Matrix.rank, ← e.finrank_map_eq, hRange, LinearMap.range_prodMap,
    (Submodule.prodEquiv H.mulVecLin.range D.mulVecLin.range).finrank_eq, Module.finrank_prod]
  rfl

/-- An identity pivot minor consumes its whole dimension from the rank budget. -/
theorem schur_rank_add_le [Fintype A] [DecidableEq I] (H : Matrix A B F)
    (U : Matrix A I F) (V : Matrix I B F) :
    (H - U * V).rank + Fintype.card I ≤ (fromBlocks H U V 1).rank := by
  classical
  let L : Matrix (A ⊕ I) (A ⊕ I) F := fromBlocks 1 (-U) 0 1
  let R : Matrix (B ⊕ I) (B ⊕ I) F := fromBlocks 1 0 (-V) 1
  have helim : L * fromBlocks H U V 1 * R = fromBlocks (H - U * V) 0 0 1 := by
    simp [L, R, Matrix.fromBlocks_multiply, sub_eq_add_neg]
  calc
    _ = (fromBlocks (H - U * V) 0 0 (1 : Matrix I I F)).rank := by
      rw [rank_diagonal_blocks, Matrix.rank_one]
    _ = (L * fromBlocks H U V 1 * R).rank := congrArg Matrix.rank helim.symm
    _ ≤ (L * fromBlocks H U V 1).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (fromBlocks H U V 1).rank := Matrix.rank_mul_le_right _ _

end RankRigidityPivotBudget

#print axioms RankRigidityPivotBudget.schur_rank_add_le
