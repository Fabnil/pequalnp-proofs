import Mathlib

open scoped BigOperators

namespace RankRigidityPivotBudget

/-- A sum of outer products changes at most the sum of their support sizes. -/
theorem card_support_sum_outer_le {F I A B : Type*} [Field F]
    [Fintype I] [Fintype A] [Fintype B]
    (u : I → A → F) (v : I → B → F) :
    letI := Classical.decEq F
    (Finset.univ.filter fun p : A × B => ∑ i, u i p.1 * v i p.2 ≠ 0).card ≤
      ∑ i, (Finset.univ.filter fun a => u i a ≠ 0).card *
        (Finset.univ.filter fun b => v i b ≠ 0).card := by
  classical
  let rect (i : I) : Finset (A × B) :=
    (Finset.univ.filter fun a => u i a ≠ 0) ×ˢ (Finset.univ.filter fun b => v i b ≠ 0)
  have hsub : (Finset.univ.filter fun p : A × B => ∑ i, u i p.1 * v i p.2 ≠ 0) ⊆
      Finset.univ.biUnion rect := by
    intro p hp
    by_contra hmiss
    apply (Finset.mem_filter.mp hp).2
    apply Finset.sum_eq_zero
    intro i hi
    have hnot : p ∉ rect i := fun hmem => hmiss (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    by_cases hu : u i p.1 = 0
    · simp [hu]
    · have hv : v i p.2 = 0 := by
        by_contra hv
        exact hnot (by simp [rect, hu, hv])
      simp [hv]
  calc
    _ ≤ (Finset.univ.biUnion rect).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (rect i).card := Finset.card_biUnion_le
    _ = _ := by simp [rect, Finset.card_product]

/-- A covering by uniform-coordinate hits bounds the number of good samples. -/
theorem covered_mass_le {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]
    (hits : I → Finset Ω) (good : Finset Ω) (width : ℕ) (counts : I → ℕ)
    (huniform : ∀ i, width * (hits i).card ≤ Fintype.card Ω * counts i)
    (hcover : ∀ ω ∈ good, ∃ i, ω ∈ hits i) :
    width * good.card ≤ Fintype.card Ω * ∑ i, counts i := by
  classical
  have hsub : good ⊆ Finset.univ.biUnion hits := by
    intro ω hω
    obtain ⟨i, hi⟩ := hcover ω hω
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  calc
    _ ≤ width * (Finset.univ.biUnion hits).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ width * ∑ i, (hits i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => huniform i)

/-- Counting form of the union and Markov bounds used to select a good minor. -/
theorem exists_good_cost_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bad : Finset Ω) (cost : Ω → ℕ) (budget : ℕ)
    (hmass : (budget + 1) * bad.card + (∑ ω, cost ω) <
      (budget + 1) * Fintype.card Ω) :
    ∃ ω, ω ∉ bad ∧ cost ω ≤ budget := by
  classical
  by_contra hnone
  let good := Finset.univ \ bad
  have hcost : ∀ ω ∈ good, budget + 1 ≤ cost ω := by
    intro ω hω
    by_contra hcost
    exact hnone ⟨ω, (Finset.mem_sdiff.mp hω).2, by omega⟩
  have hsumGood : (budget + 1) * good.card ≤ ∑ ω ∈ good, cost ω := by
    have h := Finset.sum_le_sum hcost
    simpa [Nat.mul_comm] using h
  have hsum : (budget + 1) * good.card ≤ ∑ ω, cost ω :=
    hsumGood.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp))
  have hcard : good.card + bad.card = Fintype.card Ω := by
    change (Finset.univ \ bad).card + bad.card = Fintype.card Ω
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ bad)
  have hscale := congrArg (fun n : ℕ => (budget + 1) * n) hcard
  rw [Nat.mul_add] at hscale
  omega

/-- The unconditional cost sum for independent representatives factors. -/
theorem sum_prod_factors {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℕ) (v : B → ℕ) :
    (∑ p : A × B, u p.1 * v p.2) = (∑ a, u a) * ∑ b, v b := by
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
  simp [Finset.mul_sum]

/-- Combined product budgets are controlled by the square of the total error. -/
theorem four_sum_mul_le_square {I : Type*} [Fintype I] (u v : I → ℕ) :
    4 * (∑ i, u i * v i) ≤ ((∑ i, u i) + (∑ i, v i)) ^ 2 := by
  classical
  have hprod : (∑ i, u i * v i) ≤ (∑ i, u i) * ∑ i, v i := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi)
  have hsq (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact (Nat.mul_le_mul_left 4 hprod).trans (hsq _ _)

end RankRigidityPivotBudget

#print axioms RankRigidityPivotBudget.card_support_sum_outer_le
#print axioms RankRigidityPivotBudget.covered_mass_le
#print axioms RankRigidityPivotBudget.exists_good_cost_le
#print axioms RankRigidityPivotBudget.sum_prod_factors
#print axioms RankRigidityPivotBudget.four_sum_mul_le_square
