import Mathlib

namespace PEqualNP.Research.SeparatorColorings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def prescribed (left right : Finset ι) (color : ι → Bool) : Prop :=
  (∀ i ∈ left, color i = false) ∧ ∀ i ∈ right, color i = true

open scoped Classical in
/-- Fixing the side of each component in two disjoint lists leaves all other colors free. -/
theorem prescribed_card (left right : Finset ι) (hdisjoint : Disjoint left right) :
    Fintype.card {color : ι → Bool // prescribed left right color} =
      2 ^ (Fintype.card ι - (left.card + right.card)) := by
  let outside := {i : ι // i ∉ left ∪ right}
  let extend (other : outside → Bool) (i : ι) : Bool :=
    if hl : i ∈ left then false else if hr : i ∈ right then true
    else other ⟨i, by simp [hl, hr]⟩
  have hextend (other : outside → Bool) : prescribed left right (extend other) := by
    constructor
    · intro i hi
      simp [extend, hi]
    · intro i hi
      have hleft : i ∉ left :=
        fun h => (Finset.disjoint_left.mp hdisjoint) h hi
      simp [extend, hleft, hi]
  let equiv : {color : ι → Bool // prescribed left right color} ≃ (outside → Bool) := {
    toFun := fun color i => color.val i.val
    invFun := fun other => ⟨extend other, hextend other⟩
    left_inv := by
      intro color
      apply Subtype.ext
      funext i
      change extend (fun j => color.val j.val) i = color.val i
      by_cases hl : i ∈ left
      · simp [extend, hl, color.property.1 i hl]
      · by_cases hr : i ∈ right
        · simp [extend, hl, hr, color.property.2 i hr]
        · simp [extend, hl, hr]
    right_inv := by
      intro other
      funext i
      have h : i.val ∉ left ∧ i.val ∉ right := by simpa using i.property
      change extend other i.val = other i
      simp [extend, h.1, h.2]
  }
  calc
    _ = Fintype.card (outside → Bool) := Fintype.card_congr equiv
    _ = 2 ^ (Fintype.card ι - (left.card + right.card)) := by
      have houtside : Fintype.card outside = Fintype.card ι - (left ∪ right).card := by
        change Fintype.card {i : ι // ¬ (i ∈ left ∪ right)} = _
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [Fintype.card_fun, Fintype.card_bool, houtside, Finset.card_union_of_disjoint hdisjoint]

#print axioms prescribed_card

open scoped BigOperators Classical in
/-- A two-coloring satisfies at least a `1 / 2^budget` fraction of the prescriptions. -/
theorem exists_coloring_card_ge {α : Type*} [DecidableEq α] (edges : Finset α)
    (left right : α → Finset ι) (budget : ℕ)
    (hdisjoint : ∀ e ∈ edges, Disjoint (left e) (right e))
    (hbudget : ∀ e ∈ edges, (left e).card + (right e).card ≤ budget) :
    ∃ color : ι → Bool,
      edges.card ≤ 2 ^ budget * (edges.filter fun e => prescribed (left e) (right e) color).card := by
  classical
  let colors := (Finset.univ : Finset (ι → Bool))
  let count (color : ι → Bool) := (edges.filter fun e => prescribed (left e) (right e) color).card
  let fibers (e : α) := (colors.filter (prescribed (left e) (right e))).card
  have hcolors : colors.card = 2 ^ Fintype.card ι := by
    simp [colors]
  have hfiber (e : α) (he : e ∈ edges) : colors.card ≤ 2 ^ budget * fibers e := by
    have hcard : fibers e = 2 ^ (Fintype.card ι - ((left e).card + (right e).card)) := by
      rw [show fibers e = Fintype.card {color : ι → Bool // prescribed (left e) (right e) color}
        by exact (Fintype.card_subtype _).symm]
      exact prescribed_card _ _ (hdisjoint e he)
    rw [hcolors, hcard, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := hbudget e he; omega)
  have hsum : (∑ color ∈ colors, count color) = ∑ e ∈ edges, fibers e := by
    simp only [count, fibers, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  by_contra! hnone
  have hle : colors.card * edges.card ≤ ∑ color ∈ colors, 2 ^ budget * count color := by
    rw [← Finset.mul_sum, hsum, Finset.mul_sum]
    calc
      _ = ∑ _e ∈ edges, colors.card := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hfiber
  have hlt : (∑ color ∈ colors, 2 ^ budget * count color) < colors.card * edges.card := by
    calc
      _ < ∑ _color ∈ colors, edges.card := by
        exact Finset.sum_lt_sum_of_nonempty ⟨fun _ => false, Finset.mem_univ _⟩
          (fun color _ => hnone color)
      _ = _ := by simp
  exact (not_lt_of_ge hle) hlt

#print axioms exists_coloring_card_ge

end PEqualNP.Research.SeparatorColorings
