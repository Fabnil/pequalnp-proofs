import Mathlib

namespace PEqualNP.Research.ShortRowCancellation

open scoped BigOperators

theorem short_zero_sum {ι V : Type*} [Fintype ι] [Fintype V] [AddCommGroup V]
    (v : ι → V) (hTwo : ∀ x : V, x + x = 0) (k : ℕ)
    (hCard : Fintype.card V < (Fintype.card ι).choose k) :
    ∃ H : Finset ι, H.Nonempty ∧ H.card ≤ 2 * k ∧ (∑ i ∈ H, v i) = 0 := by
  classical
  let candidates := (Finset.univ : Finset ι).powersetCard k
  let total (s : {s : Finset ι // s ∈ candidates}) := ∑ i ∈ s.val, v i
  have hFew : Fintype.card V < Fintype.card {s : Finset ι // s ∈ candidates} := by
    simpa [candidates, Finset.card_powersetCard] using hCard
  obtain ⟨s, t, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt total hFew
  let left := s.val \ t.val
  let right := t.val \ s.val
  let shared := s.val ∩ t.val
  have hLeft : Disjoint left shared := by
    exact Finset.disjoint_left.mpr fun i hi hj ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have hRight : Disjoint right shared := by
    exact Finset.disjoint_left.mpr fun i hi hj ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).1
  have hDisjoint : Disjoint left right := by
    exact Finset.disjoint_left.mpr fun i hi hj ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hLeftUnion : left ∪ shared = s.val := by
    ext i
    simp only [left, shared, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hRightUnion : right ∪ shared = t.val := by
    ext i
    simp only [right, shared, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hSame : (∑ i ∈ left, v i) = ∑ i ∈ right, v i := by
    apply add_right_cancel (b := ∑ i ∈ shared, v i)
    rw [← Finset.sum_union hLeft, ← Finset.sum_union hRight, hLeftUnion, hRightUnion]
    exact hEq
  refine ⟨left ∪ right, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hne
    apply Subtype.ext
    have hBoth := Finset.union_eq_empty.mp hempty
    rw [hBoth.1, Finset.empty_union] at hLeftUnion
    rw [hBoth.2, Finset.empty_union] at hRightUnion
    exact hLeftUnion.symm.trans hRightUnion
  · have hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).2
    have ht : t.val.card = k := (Finset.mem_powersetCard.mp t.property).2
    calc
      (left ∪ right).card ≤ left.card + right.card := Finset.card_union_le _ _
      _ ≤ s.val.card + t.val.card :=
        Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by rw [hs, ht, two_mul]
  · rw [Finset.sum_union hDisjoint, hSame, hTwo]

def bitSign {K : Type*} [Ring K] (x : ZMod 2) : K :=
  if x = 0 then 1 else -1

theorem bitSign_add {K : Type*} [Ring K] (x y : ZMod 2) :
    (bitSign (x + y) : K) = bitSign x * bitSign y := by
  have cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hTwo : (1 : ZMod 2) + 1 = 0 := by decide
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;> simp [bitSign, hTwo]

private theorem bitSign_sum {K ι : Type*} [CommRing K] (H : Finset ι) (f : ι → ZMod 2) :
    (bitSign (∑ i ∈ H, f i) : K) = ∏ i ∈ H, bitSign (f i) := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert i H hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

/-- An additive binary component cancels for all specializations on the same short set of rows. -/
theorem short_signed_row_cancellation {ι V Y K : Type*} [Fintype ι] [Fintype V]
    [AddCommGroup V] [CommRing K] (v : ι → V) (hTwo : ∀ w : V, w + w = 0)
    (readout : Y → V →+ ZMod 2) (target : ι → Y → ZMod 2) (sign : ι → Y → K)
    (hSign : ∀ i y, sign i y = bitSign (target i y + readout y (v i)))
    (k : ℕ) (hCard : Fintype.card V < (Fintype.card ι).choose k) :
    ∃ H : Finset ι, H.Nonempty ∧ H.card ≤ 2 * k ∧
      ∀ y, (∏ i ∈ H, sign i y) = bitSign (∑ i ∈ H, target i y) := by
  obtain ⟨H, hne, hsize, hsum⟩ := short_zero_sum v hTwo k hCard
  refine ⟨H, hne, hsize, fun y ↦ ?_⟩
  simp only [hSign, ← bitSign_sum, Finset.sum_add_distrib, ← map_sum, hsum, map_zero, add_zero]

end PEqualNP.Research.ShortRowCancellation

#print axioms PEqualNP.Research.ShortRowCancellation.short_zero_sum
#print axioms PEqualNP.Research.ShortRowCancellation.short_signed_row_cancellation
