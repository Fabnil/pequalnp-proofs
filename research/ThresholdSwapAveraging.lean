import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

private theorem cyclic_windows {I : Type} (S : Finset I) {q r : ℕ} [NeZero q]
    (size : S.card = q) (room : r ≤ q) (p : I → ℝ) :
    ∃ window : Fin q → Finset I,
      (∀ i, window i ⊆ S ∧ (window i).card = r) ∧
      (∑ i, ∑ t ∈ window i, p t) = (r:ℝ) * ∑ t ∈ S, p t := by
  classical
  let order : Fin q ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)).symm
  let place (i : Fin q) : Fin r ↪ I :=
    ⟨fun j => (order (i+j.castLE room)).val, fun a b same =>
      (Fin.castLEEmb room).injective ((Equiv.addLeft i).injective
        (order.injective (Subtype.ext same)))⟩
  let window (i : Fin q) : Finset I := Finset.univ.map (place i)
  refine ⟨window, ?_, ?_⟩
  · intro i
    constructor
    · intro t ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
      exact (order (i+j.castLE room)).property
    · simp [window]
  · have windowSum (i : Fin q) :
        (∑ t ∈ window i, p t) = ∑ j : Fin r, p (order (i+j.castLE room)).val :=
      Finset.sum_map _ (place i) p
    simp only [windowSum]
    rw [Finset.sum_comm]
    have allTerms (j : Fin r) :
        (∑ i : Fin q, p (order (i+j.castLE room)).val) = ∑ t ∈ S, p t := by
      calc
        _ = ∑ i : Fin q, p (order i).val :=
          Equiv.sum_comp (Equiv.addRight (j.castLE room)) (fun i => p (order i).val)
        _ = ∑ t : ↥S, p t.val := order.sum_comp (fun t => p t.val)
        _ = _ := Finset.sum_coe_sort S p
    simp only [allTerms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Average the margin of all size-`r` swaps across two equal-sized sets. -/
theorem threshold_swap_average {I : Type} (C D : Finset I) {q r : ℕ}
    (cardC : C.card = q) (cardD : D.card = q) (rPos : 0 < r) (room : r ≤ q)
    (p : I → ℝ)
    (gap : ∀ (A J : Finset I), A ⊆ C → J ⊆ D → A.card = r → J.card = r →
      (2:ℝ) ≤ (∑ i ∈ A, p i) - ∑ i ∈ J, p i) :
    2*(q:ℝ) ≤ (r:ℝ)*((∑ i ∈ C, p i)-(∑ i ∈ D, p i)) := by
  let : NeZero q := ⟨(rPos.trans_le room).ne'⟩
  obtain ⟨left, leftFits, leftSum⟩ := cyclic_windows C cardC room p
  obtain ⟨right, rightFits, rightSum⟩ := cyclic_windows D cardD room p
  calc
    2*(q:ℝ) = ∑ _ : Fin q, (2:ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i, ((∑ t ∈ left i, p t) - ∑ t ∈ right i, p t) :=
      Finset.sum_le_sum (fun i _ => gap (left i) (right i)
        (leftFits i).1 (rightFits i).1 (leftFits i).2 (rightFits i).2)
    _ = _ := by rw [Finset.sum_sub_distrib, leftSum, rightSum, mul_sub]

end PEqualNP.ResolutionCover.ScaledMaxPlus
