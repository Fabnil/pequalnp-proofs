import Mathlib

namespace PEqualNP.Research.MixedPermanentProbes

open scoped BigOperators

/-- Permanent scales by the product of all row and column factors. -/
theorem permanent_scale_rows_cols {V K : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring K] (Y : Matrix V V K) (l r : V → K) :
    Matrix.permanent (fun i j => l i * Y i j * r j) =
      ((∏ i, l i) * (∏ i, r i)) * Y.permanent := by
  simp only [Matrix.permanent, Finset.mul_sum]
  congr 1 with σ
  simp only [Finset.prod_mul_distrib]
  have hl : (∏ i, l (σ i)) = ∏ i, l i := Fintype.prod_equiv σ _ _ fun _ => rfl
  rw [hl]
  ac_rfl

/-- The row and column factors for the pivot matching gauge cancel one copy
    of the identity matching monomial. -/
theorem permanent_matching_gauge {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (Y : Matrix V V K) (pivot : V) (hdiag : ∀ i, Y i i ≠ 0) :
    let u := ∏ i, Y i i
    let a : V → K := fun i => (u / Y pivot pivot) * (Y pivot i / Y i i)
    let b : V → K := fun i => Y i pivot / Y i i
    let C : Matrix V V K := fun i j => a i * Y i j * b j
    C.permanent = (∏ i ∈ Finset.univ.erase pivot, a i * Y i pivot) * Y.permanent := by
  dsimp only
  let u := ∏ i, Y i i
  let a : V → K := fun i => (u / Y pivot pivot) * (Y pivot i / Y i i)
  let b : V → K := fun i => Y i pivot / Y i i
  change Matrix.permanent (fun i j => a i * Y i j * b j) =
    (∏ i ∈ Finset.univ.erase pivot, a i * Y i pivot) * Y.permanent
  rw [permanent_scale_rows_cols]
  congr 1
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hdiag_factor (i : V) : (a i * b i) * Y i i = a i * Y i pivot := by
    rw [mul_assoc]
    exact congrArg (a i * ·) (div_mul_cancel₀ _ (hdiag i))
  have hpivot : a pivot * Y pivot pivot = u := by
    dsimp [a]
    rw [div_self (hdiag pivot), mul_one, div_mul_cancel₀ _ (hdiag pivot)]
  have hprod : (∏ i, a i * b i) * u = ∏ i, a i * Y i pivot := by
    rw [show u = ∏ i, Y i i by rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hdiag_factor i
  rw [← Finset.prod_mul_distrib]
  apply mul_right_cancel₀ hu
  rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ pivot), hpivot, mul_comm]

/-- A product of rank-two symmetric factors contributes at most one rank-one
    summand per Boolean selection of an orientation in every block. -/
theorem tensor_sym_identity_card_le {B V J K : Type*} [Fintype B] [Fintype V]
    [Fintype J] [Field K] [DecidableEq (B → V)]
    (u v : J → B → V → K) (weight : J → K)
    (identity : ∀ x y : B → V,
      (∑ j, weight j * ∏ b, (u j b (x b) * v j b (y b) + v j b (x b) * u j b (y b))) =
        if x = y then 1 else 0) :
    (Fintype.card V) ^ Fintype.card B ≤ Fintype.card J * 2 ^ Fintype.card B := by
  classical
  let l : Matrix (B → V) (J × (B → Bool)) K := fun x j =>
    weight j.1 * ∏ b, if j.2 b then u j.1 b (x b) else v j.1 b (x b)
  let r : Matrix (J × (B → Bool)) (B → V) K := fun j y =>
    ∏ b, if j.2 b then v j.1 b (y b) else u j.1 b (y b)
  have hmul : l * r = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, ← identity]
    simp only [Fintype.sum_prod_type, l, r, mul_assoc, ← Finset.mul_sum]
    congr 1 with j
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
    let f : B → Bool → K := fun b s =>
      (if s then u j b (x b) else v j b (x b)) * (if s then v j b (y b) else u j b (y b))
    calc
      _ = ∏ b, ∑ s : Bool, f b s := (Fintype.prod_sum f).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro b _
        simp [f]
  have h := (Matrix.rank_mul_le_left l r).trans (Matrix.rank_le_card_width l)
  rw [hmul, Matrix.rank_one] at h
  simpa [Fintype.card_fun, Fintype.card_prod] using h

#print axioms permanent_scale_rows_cols
#print axioms permanent_matching_gauge
#print axioms tensor_sym_identity_card_le

end PEqualNP.Research.MixedPermanentProbes
