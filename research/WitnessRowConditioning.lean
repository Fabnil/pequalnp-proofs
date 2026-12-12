import Mathlib

namespace PEqualNP.Research.WitnessRowConditioning

open scoped BigOperators

/-- Conditional product of two independently weighted slices over shared labels. -/
theorem shared_slice_product {C A B R : Type*} [Fintype C] [Fintype A] [Fintype B]
    [CommSemiring R] (commonWeight : C → R) (leftWeight : A → R) (rightWeight : B → R)
    (left : C → A → R) (right : C → B → R) :
    (∑ z : C × A × B, commonWeight z.1 * leftWeight z.2.1 * rightWeight z.2.2 *
      left z.1 z.2.1 * right z.1 z.2.2) =
    ∑ c, commonWeight c * ((∑ a, leftWeight a * left c a) *
      (∑ b, rightWeight b * right c b)) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The alternating path has exactly one matching after the chosen copy is removed. -/
theorem path_matching_unique {n : ℕ} (hole : Fin (n + 1)) :
    ∃! f : Fin n → Fin (n + 1), Function.Injective f ∧
      (∀ i, f i = i.castSucc ∨ f i = i.succ) ∧ ∀ i, f i ≠ hole := by
  classical
  refine ⟨hole.succAbove, ⟨(Fin.strictMono_succAbove hole).injective, ?_, hole.succAbove_ne⟩, ?_⟩
  · intro i
    unfold Fin.succAbove
    split <;> simp
  · intro f hf
    obtain ⟨hInjective, hAdjacent, hAvoid⟩ := hf
    have hStrict : StrictMono f := by
      intro i j hij
      apply lt_of_le_of_ne _ (fun heq => (ne_of_lt hij) (hInjective heq))
      change (f i).val ≤ (f j).val
      change i.val < j.val at hij
      have hLeft : (f i).val ≤ i.val + 1 := by
        rcases hAdjacent i with h | h <;> simp [h]
      have hRight : j.val ≤ (f j).val := by
        rcases hAdjacent j with h | h <;> simp [h]
      omega
    apply hStrict.eq_of_range_eq (Fin.strictMono_succAbove hole)
    rw [Fin.range_succAbove]
    apply Set.eq_of_subset_of_card_le
    · rintro x ⟨i, rfl⟩
      simpa using hAvoid i
    · rw [Set.card_range_of_injective hInjective, Fintype.card_compl_set]
      simp

#print axioms shared_slice_product
#print axioms path_matching_unique

end PEqualNP.Research.WitnessRowConditioning
