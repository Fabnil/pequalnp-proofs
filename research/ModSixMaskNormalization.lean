import Mathlib

namespace ModSixMaskNormalization

/-- A used column with both colours has opposite colours in its two rows. -/
theorem opposite_rows_of_attained_column {ι : Type*}
    (colour : Bool → ι → Bool) (attained : Bool → ι → Prop)
    (columns : ∀ j, (∃ i, attained i j) →
      (∃ i, attained i j ∧ colour i j = false) ∧
      (∃ i, attained i j ∧ colour i j = true)) :
    ∀ i j, attained i j → colour i j = (i ^^ colour false j) := by
  intro i j hij
  obtain ⟨⟨a, ha, hfalse⟩, ⟨b, hb, htrue⟩⟩ := columns j ⟨i, hij⟩
  have hop : colour true j = !colour false j := by
    cases a <;> cases b <;> simp_all
  cases i <;> simp [hop]

/-- The six nonconstant Boolean tables on three residues are shifted singleton
tests and their complements. -/
theorem ternary_table :
    ∀ h : Fin 3 → Bool, (∃ j k, h j ≠ h k) →
      ∃ t : Fin 3, ∃ offset : Bool, ∀ j, h j = (offset ^^ decide (j = t)) := by
  decide

/-- The attainable part of a mixed two-by-three table is a shifted copy of the
fixed parity xor zero-trit test. -/
theorem attained_mod_six_normalization
    (colour : Bool → Fin 3 → Bool) (attained : Bool → Fin 3 → Prop)
    (nonempty : ∃ i j, attained i j)
    (rows : ∀ i, (∃ j, attained i j) →
      (∃ j, attained i j ∧ colour i j = false) ∧
      (∃ j, attained i j ∧ colour i j = true))
    (columns : ∀ j, (∃ i, attained i j) →
      (∃ i, attained i j ∧ colour i j = false) ∧
      (∃ i, attained i j ∧ colour i j = true)) :
    ∃ t : Fin 3, ∃ offset : Bool, ∀ i j, attained i j →
      colour i j = ((i ^^ offset) ^^ decide (j = t)) := by
  have hx := opposite_rows_of_attained_column colour attained columns
  obtain ⟨i, j, hij⟩ := nonempty
  obtain ⟨⟨a, ha, hfalse⟩, ⟨b, hb, htrue⟩⟩ := rows i ⟨j, hij⟩
  have hnonconstant : ∃ a b, colour false a ≠ colour false b := by
    refine ⟨a, b, ?_⟩
    intro he
    have hz := hx i a ha
    rw [he, ← hx i b hb, htrue, hfalse] at hz
    contradiction
  obtain ⟨t, offset, ht⟩ := ternary_table (colour false) hnonconstant
  refine ⟨t, offset, ?_⟩
  intro u v huv
  rw [hx u v huv, ht v, Bool.xor_assoc]

end ModSixMaskNormalization

#print axioms ModSixMaskNormalization.opposite_rows_of_attained_column
#print axioms ModSixMaskNormalization.ternary_table
#print axioms ModSixMaskNormalization.attained_mod_six_normalization
