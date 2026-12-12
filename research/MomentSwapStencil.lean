import Mathlib

open scoped BigOperators

namespace MomentSwapStencil

variable {J A : Type*} [Fintype J] [DecidableEq J]

def flip (j : J) : (J → Bool) ≃ (J → Bool) where
  toFun z i := if i = j then !z i else z i
  invFun z i := if i = j then !z i else z i
  left_inv z := by
    funext i
    by_cases h : i = j <;> simp [h]
  right_inv z := by
    funext i
    by_cases h : i = j <;> simp [h]

def sign (z : J → Bool) : ℤ :=
  ∏ i, if z i then -1 else 1

theorem sign_flip (j : J) (z : J → Bool) : sign (flip j z) = - sign z := by
  have split (v : J → Bool) :
      sign v = (∏ i ∈ Finset.univ.erase j, if v i then (-1 : ℤ) else 1) *
        (if v j then -1 else 1) := by
    unfold sign
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
  have same :
      (∏ i ∈ Finset.univ.erase j, if flip j z i then (-1 : ℤ) else 1) =
      (∏ i ∈ Finset.univ.erase j, if z i then (-1 : ℤ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [flip, (Finset.mem_erase.mp hi).1]
  rw [split, split z, same]
  cases h : z j <;> simp [flip, h]

theorem alternating_sum_zero (j : J) (g : (J → Bool) → ℤ)
    (blind : ∀ z, g (flip j z) = g z) : ∑ z, sign z * g z = 0 := by
  have e := Equiv.sum_comp (flip j) (fun z => sign z * g z)
  simp only [sign_flip, blind, neg_mul, Finset.sum_neg_distrib] at e
  omega

theorem off_apex_sum (j : J) (g : (J → Bool) → ℤ)
    (blind : ∀ z, g (flip j z) = g z) (apex : J → Bool) :
    ∑ z ∈ Finset.univ.erase apex, sign z * g z = -(sign apex * g apex) := by
  classical
  have h := Finset.sum_erase_add Finset.univ (fun z => sign z * g z)
    (Finset.mem_univ apex)
  rw [alternating_sum_zero j g blind] at h
  omega

/-- Each input coordinate reads at most one selector. A feature of
smaller order than the number of selectors misses one selector. -/
theorem moment_cancels [DecidableEq A] (S : Finset A) (tag : A → J)
    (read : A → Bool → Bool) (small : S.card < Fintype.card J) :
    ∑ z : J → Bool, sign z *
      (∏ i ∈ S, if read i (z (tag i)) then (1 : ℤ) else 0) = 0 := by
  have hcard : (S.image tag).card < (Finset.univ : Finset J).card := by
    simpa using (Finset.card_image_le.trans_lt small)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  apply alternating_sum_zero j
  intro z
  apply Finset.prod_congr rfl
  intro i hi
  have hne : tag i ≠ j := fun h => hj (Finset.mem_image.mpr ⟨i, hi, h⟩)
  simp [flip, hne]

omit [DecidableEq J] in
/-- Bounding large indices by a common cap leaves a strictly decreasing
sum whenever a chosen position is replaced by a smaller partner below the cap. -/
theorem capped_potential_drop (old new : J → ℕ) (cap : ℕ)
    (ordered : ∀ i, new i ≤ old i)
    (replaced : ∃ i, new i < old i ∧ new i < cap) :
    (∑ i, min (new i) cap) < ∑ i, min (old i) cap := by
  obtain ⟨i, hi, hiCap⟩ := replaced
  apply Finset.sum_lt_sum
  · intro j _
    exact min_le_min (ordered j) le_rfl
  · exact ⟨i, Finset.mem_univ i,
      (min_le_left _ _).trans_lt (lt_min hi hiCap)⟩

end MomentSwapStencil
