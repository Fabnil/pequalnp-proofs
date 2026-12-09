import Mathlib

namespace PEqualNP.Research.SurjectivePairedLift

/-- True denotes a real row and false denotes its paired dummy row. -/
def marked {ι κ : Type*} [DecidableEq ι]
    (input : ι → κ → Bool) (place : κ → Equiv.Perm ι)
    (row : Bool × ι) (column : Sum (κ × ι) ι) : Bool :=
  match column with
  | .inl (group, slot) => decide (place group row.2 = slot) &&
      decide (row.1 = input row.2 group)
  | .inr anchor => !row.1 && decide (row.2 = anchor)

/-- Every physical column is a valid one-hot column, including on negative inputs. -/
theorem exactly_one_per_column {ι κ : Type*} [DecidableEq ι]
    (input : ι → κ → Bool) (place : κ → Equiv.Perm ι)
    (column : Sum (κ × ι) ι) :
    ∃! row, marked input place row column = true := by
  cases column with
  | inl cell =>
    obtain ⟨group, slot⟩ := cell
    let i := (place group).symm slot
    refine ⟨(input i group, i), ?_, ?_⟩
    · simp [marked, i]
    · rintro ⟨bit, j⟩ hj
      have h : place group j = slot ∧ bit = input j group := by
        simpa [marked] using hj
      have hji : j = i := (Equiv.eq_symm_apply (place group)).mpr h.1
      subst j
      exact Prod.ext h.2 rfl
  | inr anchor =>
    refine ⟨(false, anchor), by simp [marked], ?_⟩
    rintro ⟨bit, j⟩ hj
    have h : bit = false ∧ j = anchor := by simpa [marked] using hj
    exact Prod.ext h.1 h.2

/-- The anchored dummy rows are always occupied. The real rows are occupied
exactly when every logical row contains a mark. -/
theorem no_empty_rows_iff {ι κ : Type*} [DecidableEq ι]
    (input : ι → κ → Bool) (place : κ → Equiv.Perm ι) :
    (∀ row, ∃ column, marked input place row column = true) ↔
      ∀ i, ∃ group, input i group = true := by
  constructor
  · intro hall i
    obtain ⟨column, hc⟩ := hall (true, i)
    cases column with
    | inl cell =>
      obtain ⟨group, slot⟩ := cell
      have h : place group i = slot ∧ true = input i group := by
        simpa [marked] using hc
      exact ⟨group, h.2.symm⟩
    | inr anchor => simp [marked] at hc
  · rintro hall ⟨bit, i⟩
    cases bit with
    | false => exact ⟨.inr i, by simp [marked]⟩
    | true =>
      obtain ⟨group, hg⟩ := hall i
      exact ⟨.inl (group, place group i), by simp [marked, hg]⟩

/-- Outside the privately paired slot, a query in a group is constant. -/
theorem unmatched_query_zero {ι κ : Type*} [DecidableEq ι]
    (input : ι → κ → Bool) (place : κ → Equiv.Perm ι)
    (row : Bool × ι) (group : κ) (slot : ι)
    (h : place group row.2 ≠ slot) :
    marked input place row (.inl (group, slot)) = false := by
  simp [marked, h]

end PEqualNP.Research.SurjectivePairedLift

#print axioms PEqualNP.Research.SurjectivePairedLift.exactly_one_per_column
#print axioms PEqualNP.Research.SurjectivePairedLift.no_empty_rows_iff
#print axioms PEqualNP.Research.SurjectivePairedLift.unmatched_query_zero
