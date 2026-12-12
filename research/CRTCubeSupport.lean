import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.CRTCubeSupport

variable {α R : Type*} [DecidableEq α] [Ring R]

def subsetEval (terms : Finset (Finset α)) (coefficient : Finset α → R) (bits : Finset α) : R :=
  ∑ t ∈ terms, if t ⊆ bits then coefficient t else 0

theorem alternating_sum_cancel {s : Finset α} {i : α} (hi : i ∈ s)
    (f : Finset α → R)
    (h : ∀ x ∈ (s.erase i).powerset, f (insert i x) = f x) :
    ∑ x ∈ s.powerset, (-1 : R) ^ x.card * f x = 0 := by
  have hins : insert i (s.erase i) = s := Finset.insert_erase hi
  nth_rw 1 [← hins]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i s)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x hx
  have hix : i ∉ x := Finset.notMem_of_mem_powerset_of_notMem hx (Finset.notMem_erase i s)
  rw [Finset.card_insert_of_notMem hix, pow_succ, h x hx, mul_neg_one, neg_mul, add_neg_cancel]

theorem alternating_sum_subsetEval_zero (s : Finset α) (terms : Finset (Finset α))
    (coefficient : Finset α → R) (hmiss : ∀ t ∈ terms, ∃ i ∈ s, i ∉ t) :
    ∑ x ∈ s.powerset, (-1 : R) ^ x.card * subsetEval terms coefficient x = 0 := by
  simp only [subsetEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨i, hi, hit⟩ := hmiss t ht
  apply alternating_sum_cancel hi
  intro x _
  have heq : t ⊆ insert i x ↔ t ⊆ x := by
    constructor
    · intro hin a ha
      rcases Finset.mem_insert.mp (hin ha) with rfl | hax
      · exact False.elim (hit ha)
      · exact hax
    · intro htx a ha
      exact Finset.mem_insert_of_mem (htx ha)
  simp only [heq]

theorem exists_nonempty_subsetEval_nonzero (s : Finset α) (terms : Finset (Finset α))
    (coefficient : Finset α → R) (hmiss : ∀ t ∈ terms, ∃ i ∈ s, i ∉ t)
    (hzero : subsetEval terms coefficient ∅ ≠ 0) :
    ∃ x ⊆ s, x.Nonempty ∧ subsetEval terms coefficient x ≠ 0 := by
  classical
  by_contra hs
  have hsum := alternating_sum_subsetEval_zero s terms coefficient hmiss
  have hsingle :
      (∑ x ∈ s.powerset, (-1 : R) ^ x.card * subsetEval terms coefficient x) =
        subsetEval terms coefficient ∅ := by
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro x hx hne
      have hnonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hv : subsetEval terms coefficient x = 0 := by
        by_contra hvalue
        exact hs ⟨x, Finset.mem_powerset.mp hx, hnonempty, hvalue⟩
      rw [hv, mul_zero]
    · simp
  exact hzero (hsingle.symm.trans hsum)

end PEqualNP.Research.CRTCubeSupport

#print axioms PEqualNP.Research.CRTCubeSupport.alternating_sum_cancel
#print axioms PEqualNP.Research.CRTCubeSupport.alternating_sum_subsetEval_zero
#print axioms PEqualNP.Research.CRTCubeSupport.exists_nonempty_subsetEval_nonzero
