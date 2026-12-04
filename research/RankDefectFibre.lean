import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin

namespace PEqualNP.ResolutionCover.RankDefectFibre

/-- Every other image value takes at least one source outside the selected fibre. -/
theorem fibre_add_image_card {α β : Type*} [DecidableEq β]
    (source : Finset α) (f : α → β) (y : β) :
    (source.filter fun x => f x = y).card + (source.image f).card ≤ source.card + 1 := by
  let other := source.filter fun x => f x ≠ y
  have cover : source.image f ⊆ insert y (other.image f) := by
    intro value member
    obtain ⟨x, fromSource, rfl⟩ := Finset.mem_image.mp member
    by_cases same : f x = y
    · simp [same]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨fromSource, same⟩, rfl⟩
  have rank : (source.image f).card ≤ other.card + 1 :=
    (Finset.card_le_card cover).trans
      ((Finset.card_insert_le y _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have partition : (source.filter fun x => f x = y).card + other.card = source.card :=
    Finset.card_filter_add_card_filter_not (s := source) (fun x => f x = y)
  omega

/-- With defect at most (s-1), each output has at most (s) sources. -/
theorem fibre_le_of_rank {α β : Type*} [DecidableEq β]
    (source : Finset α) (f : α → β) (y : β) (s : ℕ)
    (highRank : source.card + 1 ≤ (source.image f).card + s) :
    (source.filter fun x => f x = y).card ≤ s := by
  have budget := fibre_add_image_card source f y
  omega

/-- An ordered map moves a point by at most the number of omitted outputs. -/
theorem displacement_add_rank_le {m : ℕ} (f : Fin m → Fin m) (ordered : Monotone f)
    (q : Fin m) :
    ((Finset.univ.image f).card + (f q).val ≤ m + q.val) ∧
      ((Finset.univ.image f).card + q.val ≤ m + (f q).val) := by
  have upper : Finset.univ.image f ⊆ (Finset.Iio q).image f ∪ Finset.Ici (f q) := by
    intro y member
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp member
    apply Finset.mem_union.mpr
    by_cases below : f x < f q
    · have hx : x < q := lt_of_not_ge fun h => (not_lt_of_ge (ordered h)) below
      exact Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_Iio.mpr hx, rfl⟩)
    · exact Or.inr (Finset.mem_Ici.mpr (le_of_not_gt below))
  have lower : Finset.univ.image f ⊆ Finset.Iic (f q) ∪ (Finset.Ioi q).image f := by
    intro y member
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp member
    apply Finset.mem_union.mpr
    by_cases above : f q < f x
    · have hx : q < x := lt_of_not_ge fun h => (not_lt_of_ge (ordered h)) above
      exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_Ioi.mpr hx, rfl⟩)
    · exact Or.inl (Finset.mem_Iic.mpr (le_of_not_gt above))
  have rankUpper := (Finset.card_le_card upper).trans (Finset.card_union_le _ _)
  have rankLower := (Finset.card_le_card lower).trans (Finset.card_union_le _ _)
  have below : ((Finset.Iio q).image f).card ≤ q.val :=
    @Fin.card_Iio m q ▸ Finset.card_image_le
  have above : ((Finset.Ioi q).image f).card ≤ m - 1 - q.val :=
    @Fin.card_Ioi m q ▸ Finset.card_image_le
  rw [Fin.card_Ici] at rankUpper
  rw [Fin.card_Iic] at rankLower
  have qBound := q.isLt
  have yBound := (f q).isLt
  omega

end PEqualNP.ResolutionCover.RankDefectFibre
