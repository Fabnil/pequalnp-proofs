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

end PEqualNP.Research.SeparatorColorings
