import Mathlib

namespace PEqualNP.Research.ModularAffineBlocks

/-- The product count for the arbitrary residual parameters and the independent
homogeneous block parameters. -/
theorem card_block_solutions {A B : Type*} [Fintype A] [Fintype B]
    (R : A → Prop) [DecidablePred R] (Q : B → Prop) [DecidablePred Q] (m : ℕ) :
    Fintype.card {u : A × (Fin m → B) // R u.1 ∧ ∀ i, Q (u.2 i)} =
      Fintype.card {a : A // R a} * (Fintype.card {b : B // Q b}) ^ m := by
  let e : {u : A × (Fin m → B) // R u.1 ∧ ∀ i, Q (u.2 i)} ≃
      {a : A // R a} × (Fin m → {b : B // Q b}) :=
    Equiv.subtypeProdEquivProd.trans <| Equiv.prodCongr (Equiv.refl _) Equiv.subtypePiEquivPi
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- If the count of one homogeneous block is a power of two, its copies can be
reduced modulo any positive period of two in the counting ring. -/
theorem reduce_homogeneous_blocks {p : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (R : A → Prop) [DecidablePred R] (Q : B → Prop) [DecidablePred Q]
    (m t e : ℕ) (blockCard : Fintype.card {b : B // Q b} = 2 ^ e)
    (period : (2 : ZMod p) ^ t = 1) :
    (Fintype.card {u : A × (Fin m → B) // R u.1 ∧ ∀ i, Q (u.2 i)} : ZMod p) =
      (Fintype.card {u : A × (Fin (m % t) → B) // R u.1 ∧ ∀ i, Q (u.2 i)} : ZMod p) := by
  simp only [card_block_solutions, blockCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  calc
    ((2 : ZMod p) ^ e) ^ m = ((2 : ZMod p) ^ e) ^ (m % t + t * (m / t)) := by
      rw [Nat.mod_add_div]
    _ = ((2 : ZMod p) ^ e) ^ (m % t) := by
      have blockPeriod : ((2 : ZMod p) ^ e) ^ t = 1 := by
        rw [← pow_mul, Nat.mul_comm e t, pow_mul, period, one_pow]
      rw [pow_add, pow_mul _ t, blockPeriod, one_pow, mul_one]

end PEqualNP.Research.ModularAffineBlocks

#print axioms PEqualNP.Research.ModularAffineBlocks.card_block_solutions
#print axioms PEqualNP.Research.ModularAffineBlocks.reduce_homogeneous_blocks
