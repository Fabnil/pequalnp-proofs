import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PEqualNP.ResolutionCover.SliceComparator.WeightedRetractionExchange

noncomputable section

def basisWeight {Index : Type*} (weight : Index → ℝ) (basis : Finset Index) : ℝ :=
  ∏ i ∈ basis, (weight i)⁻¹

theorem basisWeight_exchange {Index : Type*} [DecidableEq Index]
    (weight : Index → ℝ) (positive : ∀ i, 0 < weight i) (basis : Finset Index)
    (i j : Index) (present : i ∈ basis) (absent : j ∉ basis) :
    basisWeight weight basis * (weight i / weight j) =
      basisWeight weight (insert j (basis.erase i)) := by
  have absentErase : j ∉ basis.erase i :=
    fun h => absent (Finset.erase_subset _ _ h)
  unfold basisWeight
  rw [Finset.prod_insert absentErase,
    ← Finset.prod_erase_mul basis (fun k => (weight k)⁻¹) present]
  field_simp [(positive i).ne', (positive j).ne']

/-- The reciprocal basis weights pay for all terms in one exchange
estimate. The hypotheses state precisely the required local exchanges
for the support of the quotient-basis representation at index j. -/
theorem rpow_exchange_average_le {Index : Type*} [Fintype Index] [DecidableEq Index]
    (bases : Finset (Finset Index)) (support : Finset Index → Finset Index)
    (weight : Index → ℝ) (positive : ∀ i, 0 < weight i) (j : Index)
    (α : ℝ) (exponent_pos : 0 < α) (exponent_bound : α * (Fintype.card Index : ℝ) ≤ 1)
    (inside : ∀ B ∈ bases, j ∉ B → support B ⊆ B)
    (exchange : ∀ B ∈ bases, j ∉ B → ∀ i ∈ support B, insert j (B.erase i) ∈ bases) :
    (∑ B ∈ bases.filter (fun B => j ∉ B),
      basisWeight weight B * (1 + ∑ i ∈ support B, weight i / weight j) ^ α)
      ≤ ∑ B ∈ bases, basisWeight weight B := by
  classical
  let present := bases.filter (fun B => j ∈ B)
  let absent := bases.filter (fun B => j ∉ B)
  let pairs := (absent ×ˢ (Finset.univ : Finset Index)).filter (fun pair => pair.2 ∈ support pair.1)
  let switch : Finset Index × Index → Finset Index × Index :=
    fun pair => (insert j (pair.1.erase pair.2), pair.2)
  have nonneg (B : Finset Index) : 0 ≤ basisWeight weight B := by
    unfold basisWeight
    exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (positive i).le
  have properties {pair : Finset Index × Index} (hp : pair ∈ pairs) :
      pair.1 ∈ bases ∧ j ∉ pair.1 ∧ pair.2 ∈ support pair.1 := by
    have filter := Finset.mem_filter.mp hp
    have hB := Finset.mem_filter.mp (Finset.mem_product.mp filter.1).1
    exact ⟨hB.1, hB.2, filter.2⟩
  have switchSubset : pairs.image switch ⊆ present ×ˢ (Finset.univ : Finset Index) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hB, hJ, hi⟩ := properties hq
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨exchange q.1 hB hJ q.2 hi, Finset.mem_insert_self _ _⟩, Finset.mem_univ _⟩
  have restore {pair : Finset Index × Index} (hp : pair ∈ pairs) :
      insert (switch pair).2 ((switch pair).1.erase j) = pair.1 := by
    obtain ⟨hB, hJ, hi⟩ := properties hp
    have hErase : j ∉ pair.1.erase pair.2 := fun h => hJ (Finset.erase_subset _ _ h)
    change insert pair.2 ((insert j (pair.1.erase pair.2)).erase j) = pair.1
    rw [Finset.erase_insert hErase, Finset.insert_erase (inside pair.1 hB hJ hi)]
  have switchInj : Set.InjOn switch pairs := by
    intro p hp q hq eq
    apply Prod.ext
    · rw [← restore hp, ← restore hq, eq]
    · have second : (switch p).2 = (switch q).2 := congrArg Prod.snd eq
      exact second
  have swapsBound :
      (∑ B ∈ absent, ∑ i ∈ support B, basisWeight weight B * (weight i / weight j))
        ≤ (Fintype.card Index : ℝ) * ∑ B ∈ present, basisWeight weight B := by
    calc
      _ = ∑ p ∈ pairs, basisWeight weight p.1 * (weight p.2 / weight j) := by
        symm
        apply Finset.sum_finset_product
        intro p
        simp [pairs]
      _ ≤ ∑ p ∈ present ×ˢ (Finset.univ : Finset Index), basisWeight weight p.1 := by
        apply Finset.sum_le_sum_of_injOn switch switchInj switchSubset
        · intro p hp
          obtain ⟨hB, hJ, hi⟩ := properties hp
          exact (basisWeight_exchange weight positive p.1 p.2 j
            (inside p.1 hB hJ hi) hJ).le
        · intro p _ _
          exact nonneg p.1
      _ = _ := by
        rw [Finset.sum_product]
        simp [Finset.mul_sum]
  have cardPositive : (1 : ℕ) ≤ Fintype.card Index := by
    have h : (Finset.univ : Finset Index).Nonempty := ⟨j, Finset.mem_univ _⟩
    exact Nat.succ_le_of_lt (by simpa using h.card_pos)
  have exponent_le : α ≤ 1 := by
    calc
      α = α * 1 := (mul_one _).symm
      _ ≤ α * (Fintype.card Index : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ exponent_pos.le
        exact_mod_cast cardPositive
      _ ≤ 1 := exponent_bound
  change (∑ B ∈ absent,
    basisWeight weight B * (1 + ∑ i ∈ support B, weight i / weight j) ^ α) ≤ _
  calc
    _ ≤ ∑ B ∈ absent,
        basisWeight weight B * (1 + α * ∑ i ∈ support B, weight i / weight j) := by
      apply Finset.sum_le_sum
      intro B _
      apply mul_le_mul_of_nonneg_left _ (nonneg B)
      apply rpow_one_add_le_one_add_mul_self _ exponent_pos.le exponent_le
      have h : 0 ≤ ∑ i ∈ support B, weight i / weight j :=
        Finset.sum_nonneg fun i _ => div_nonneg (positive i).le (positive j).le
      linarith
    _ = (∑ B ∈ absent, basisWeight weight B) + α *
        ∑ B ∈ absent, ∑ i ∈ support B, basisWeight weight B * (weight i / weight j) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (∑ B ∈ absent, basisWeight weight B) + ∑ B ∈ present, basisWeight weight B := by
      refine add_le_add le_rfl ?_
      refine (mul_le_mul_of_nonneg_left swapsBound exponent_pos.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun B _ => nonneg B) exponent_bound
    _ = _ := by
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not bases (fun B => j ∈ B) (basisWeight weight)

end

end PEqualNP.ResolutionCover.SliceComparator.WeightedRetractionExchange
