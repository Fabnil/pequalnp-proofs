import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace CauchyAgreement

private def dyadic (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n :=
  pow_pos (by norm_num) _

private theorem dyadic_le_one (n : ℕ) : dyadic n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem dyadic_lt_one {n : ℕ} (hn : 0 < n) : dyadic n < 1 := by
  unfold dyadic
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn)

private theorem prod_lower (s : Finset ℕ) :
    1 - ∑ n ∈ s, dyadic n ≤ ∏ n ∈ s, (1 - dyadic n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have step := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (dyadic_le_one i))
    have positive := mul_nonneg (dyadic_pos i).le
      (Finset.sum_nonneg fun j _ => (dyadic_pos j).le : 0 ≤ ∑ j ∈ s, dyadic j)
    nlinarith

private theorem finite_tail_lt (s : Finset ℕ) (d : ℕ) (hd : ∀ i ∈ s, d < i) :
    (∑ i ∈ s, dyadic i) < dyadic d := by
  let limit := d + 1 + (s.sup id + 1)
  have interval : s ⊆ Finset.Ico (d + 1) limit := by
    intro i hi
    have upper : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨hd i hi, by dsimp [limit]; omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg interval (fun i _ _ => (dyadic_pos i).le)).trans_lt
  have geom := geom_sum_Ico_mul_neg (1 / 2 : ℚ) (m := d + 1) (n := limit) (by dsimp [limit]; omega)
  have strict := dyadic_pos limit
  unfold dyadic at strict ⊢
  rw [pow_succ] at geom
  linarith

private theorem factor_nonneg (d : ℕ) : 0 ≤ 1 - dyadic d := sub_nonneg.mpr (dyadic_le_one d)

private theorem factor_le_one (d : ℕ) : 1 - dyadic d ≤ 1 := sub_le_self _ (dyadic_pos d).le

private theorem smaller_factor {s t : Finset ℕ} {d : ℕ} (hs : d ∈ s)
    (ht : ∀ i ∈ t, d < i) :
    (∏ i ∈ s, (1 - dyadic i)) < ∏ i ∈ t, (1 - dyadic i) := by
  calc
    _ ≤ ∏ i ∈ {d}, (1 - dyadic i) := Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.singleton_subset_iff.mpr hs) (fun i _ => factor_nonneg i) (fun i _ _ => factor_le_one i)
    _ = 1 - dyadic d := by simp
    _ < 1 - ∑ i ∈ t, dyadic i := sub_lt_sub_left (finite_tail_lt t d ht) 1
    _ ≤ _ := prod_lower t

/-- Products of the normalized dyadic pole differences distinguish all finite exponent sets. -/
theorem dyadic_products_injective {s t : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
    (equal : (∏ i ∈ s, (1 - (1 / 2 : ℚ) ^ i)) = ∏ i ∈ t, (1 - (1 / 2 : ℚ) ^ i)) :
    s = t := by
  change (∏ i ∈ s, (1 - dyadic i)) = ∏ i ∈ t, (1 - dyadic i) at equal
  by_contra different
  let left := s \ t
  let right := t \ s
  have nonempty : (left ∪ right).Nonempty := by
    by_contra hn
    apply different
    ext i
    have absent : i ∉ left ∪ right := fun h => hn ⟨i, h⟩
    simpa [left, right, iff_iff_implies_and_implies] using absent
  let d := (left ∪ right).min' nonempty
  have present : d ∈ left ∪ right := Finset.min'_mem _ _
  have ge {i : ℕ} (hi : i ∈ left ∪ right) : d ≤ i := Finset.min'_le _ _ hi
  have disj : Disjoint left right := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have common : 0 < ∏ i ∈ s ∩ t, (1 - dyadic i) := by
    exact Finset.prod_pos fun i hi => sub_pos.mpr (dyadic_lt_one (hs i (Finset.mem_inter.mp hi).1))
  have cancelled : (∏ i ∈ left, (1 - dyadic i)) = ∏ i ∈ right, (1 - dyadic i) := by
    apply mul_left_cancel₀ common.ne'
    dsimp [left, right]
    rw [Finset.prod_inter_mul_prod_sdiff, Finset.inter_comm s t, Finset.prod_inter_mul_prod_sdiff]
    exact equal
  rcases Finset.mem_union.mp present with hd | hd
  · apply (ne_of_lt (smaller_factor hd _)) cancelled
    exact fun i hi => lt_of_le_of_ne (ge (Finset.mem_union_right _ hi))
      (fun h => Finset.disjoint_left.mp disj hd (h ▸ hi))
  · apply (ne_of_lt (smaller_factor hd _)) cancelled.symm
    exact fun i hi => lt_of_le_of_ne (ge (Finset.mem_union_left _ hi))
      (fun h => Finset.disjoint_left.mp disj (h ▸ hi) hd)

end CauchyAgreement
