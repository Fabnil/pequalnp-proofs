import EndpointPivotMean
import EndpointBudgetTransfer

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- An exact positive bottom input contributes an additional third of a
preserved drop, even when the error bound holds only on a promise. -/
theorem promised_drop_count_le_of_third {n q s t : ℕ} {I : Type*} [Fintype I]
    {P : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool} {B : Fin n → Bool}
    (bottomMem : P (fun _ => false)) (bottomTrue : f (fun _ => false) = true)
    (left right : Fin q → Fin n → Bool) (up : ∀ i, left i ≤ right i)
    (final : ∀ i, right i ≤ B) (ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j)
    (legalLeft : ∀ i, P (left i)) (legalRight : ∀ i, P (right i))
    (yes : ∀ i, f (left i) = true) (no : ∀ i, f (right i) = false)
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, P X → endpointError f F mass X ≤ 1/3)
    (perfect : endpointError f F mass (fun _ => false) = 0) : q ≤ 3*(2^t-1)-1 := by
  classical
  by_cases positive : 0 < q
  swap
  · omega
  let bot : Fin n → Bool := fun _ => false
  let firstLeft (i : Fin q) : Fin n → Bool := if i.val = 0 then bot else left i
  have exactBottom (X : Fin n → Bool) : bot ≤ X := fun i => Bool.false_le (X i)
  have fromBottom (i : Fin q) : firstLeft i ≤ right i := by
    by_cases first : i.val = 0
    · simpa only [firstLeft,first,ite_true] using exactBottom (right i)
    · simpa only [firstLeft,first,ite_false] using up i
  have stillOrdered {i j : Fin q} (lt : i < j) : right i ≤ firstLeft j := by
    have notFirst : j.val ≠ 0 := by
      have values : i.val < j.val := lt
      omega
    simpa only [firstLeft,notFirst,ite_false] using ordered lt
  have legalFirstLeft (i : Fin q) : P (firstLeft i) := by
    by_cases first : i.val = 0
    · simpa only [firstLeft,first,ite_true] using bottomMem
    · simpa only [firstLeft,first,ite_false] using legalLeft i
  have adjustedYes (i : Fin q) : f (firstLeft i) = true := by
    by_cases first : i.val = 0
    · simpa only [firstLeft,first,ite_true] using bottomTrue
    · simpa only [firstLeft,first,ite_false] using yes i
  let gain (i : Fin q) : ℝ := if i.val = 0 then 1/3 else 0
  have leftLoss (i : Fin q) : (∑ j, if F j (firstLeft i) = true then 0 else mass j) ≤ 1/3-gain i := by
    by_cases first : i.val = 0
    · simpa only [firstLeft,first,ite_true,gain,sub_self,endpointError,bottomTrue] using perfect.le
    · simpa only [gain,first,ite_false,sub_zero,endpointError,adjustedYes i] using
        error (firstLeft i) (legalFirstLeft i)
  have rightLoss (i : Fin q) : (∑ j, if F j (right i) = false then 0 else mass j) ≤ (1/3 : ℝ) := by
    simpa only [endpointError,no i] using error (right i) (legalRight i)
  have rankWitness (j : I) : ∃ R : (Fin n → Bool) → ℕ, Monotone R ∧
      (∀ ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R X < R Y) ∧
      ∀ X, R X ≤ 2^t-1 := by
    obtain ⟨R,mono,drops,cap,_,_⟩ := monotone_rank_guards_of_negationComputes (compiled j)
    exact ⟨R,mono,drops,fun X => by have := cap X; omega⟩
  choose R mono drops cap using rankWitness
  have gap := averaged_rank_gap_of_heterogeneous_drops bot B (exactBottom B)
    firstLeft right (fun i => exactBottom (firstLeft i)) fromBottom final (fun _ _ lt => stillOrdered lt)
    F R mono (fun j => drops j) mass nonneg total (fun i => 1/3-gain i) (fun _ => 1/3)
    leftLoss rightLoss
  have survival : (∑ i : Fin q, (1-(1/3-gain i)-(1/3))) = ((q : ℝ)+1)/3 := calc
    _ = ∑ i : Fin q, ((1/3 : ℝ)+gain i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show (∑ i : Fin q, gain i) = (1/3 : ℝ) from CriticalPair.sum_gain_at_first positive (1/3)]
      ring
  have sizeCap : (∑ j, mass j*((R j B : ℝ)-(R j bot : ℝ))) ≤ ((2^t-1 : ℕ) : ℝ) := calc
    _ ≤ ∑ j, mass j*((2^t-1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (nonneg j)
      have allowed : (R j B : ℝ) ≤ ((2^t-1 : ℕ) : ℝ) := by exact_mod_cast cap j B
      linarith [Nat.cast_nonneg (α:=ℝ) (R j bot)]
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  rw [survival] at gap
  have realBound : (q : ℝ)+1 ≤ 3*((2^t-1 : ℕ) : ℝ) := by linarith
  have bound : q+1 ≤ 3*(2^t-1) := by exact_mod_cast realBound
  omega

end PEqualNP.ResolutionCover.SliceComparator
