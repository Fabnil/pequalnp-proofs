import Mathlib

namespace PEqualNP.Research.SparsePadDependence

/-- A dependence with nonzero coefficients cannot have exactly one nonzero
entry in any column. -/
theorem dependence_excludes_singleton
    {R K : Type*} [DecidableEq R] [Field K] [DecidableEq K]
    (rows : Finset R) (coefficient entry : R → K)
    (nonzero : ∀ i ∈ rows, coefficient i ≠ 0)
    (relation : ∑ i ∈ rows, coefficient i * entry i = 0) :
    (rows.filter fun i => entry i ≠ 0).card ≠ 1 := by
  intro one
  obtain ⟨i, unique⟩ := Finset.card_eq_one.mp one
  have member : i ∈ rows.filter (fun j => entry j ≠ 0) := by simp [unique]
  have selected : i ∈ rows ∧ entry i ≠ 0 := Finset.mem_filter.mp member
  have sumSingle : ∑ j ∈ rows, coefficient j * entry j = coefficient i * entry i := by
    apply Finset.sum_eq_single_of_mem i selected.1
    intro j member different
    have vanishes : entry j = 0 := by
      by_contra nonzeroEntry
      have h : j ∈ rows.filter fun k => entry k ≠ 0 :=
        Finset.mem_filter.mpr ⟨member, nonzeroEntry⟩
      rw [unique, Finset.mem_singleton] at h
      exact different h
    rw [vanishes, mul_zero]
  rw [sumSingle] at relation
  exact (mul_ne_zero (nonzero i selected.1) selected.2) relation

/-- The signed gain at a column is bounded by the number of ordered pairs of
true hits when the active predictions cannot have size one. -/
theorem gain_le_ordered_hits (hits active : ℕ)
    (included : hits ≤ active) (excludesOne : active ≠ 1) :
    2 * (hits : ℤ) - (active : ℤ) ≤ (hits : ℤ) * ((hits : ℤ) - 1) := by
  have inclusion : (hits : ℤ) ≤ (active : ℤ) := by exact_mod_cast included
  by_cases few : hits ≤ 1
  · interval_cases hits <;> omega
  · have bound : 2 ≤ (hits : ℤ) := by omega
    have used : 0 ≤ (hits : ℤ) * ((hits : ℤ) - 2) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    nlinarith

/-- Columnwise gain inequality for a family of predictions sharing a nonzero
linear relation. The right hand side uses only true hits. -/
theorem dependent_columns_gain_bound
    {R C K : Type*} [DecidableEq R] [Field K] [DecidableEq K]
    (rows : Finset R) (cols : Finset C) (coefficient : R → K)
    (entry : R → C → K) (target : R → C → Bool)
    (nonzero : ∀ i ∈ rows, coefficient i ≠ 0)
    (relation : ∀ j ∈ cols, ∑ i ∈ rows, coefficient i * entry i j = 0) :
    let active := fun j => (rows.filter fun i => entry i j ≠ 0).card
    let hits := fun j => (rows.filter fun i => entry i j ≠ 0 ∧ target i j = true).card
    (∑ j ∈ cols, (2 * (hits j : ℤ) - (active j : ℤ))) ≤
      ∑ j ∈ cols, ((hits j : ℤ) * ((hits j : ℤ) - 1)) := by
  dsimp only
  apply Finset.sum_le_sum
  intro j member
  refine gain_le_ordered_hits _ _ ?_ ?_
  · apply Finset.card_le_card
    intro i included
    obtain ⟨belongs, nonzeroEntry, _⟩ := Finset.mem_filter.mp included
    exact Finset.mem_filter.mpr ⟨belongs, nonzeroEntry⟩
  · exact dependence_excludes_singleton rows coefficient (fun i => entry i j)
       nonzero (relation j member)

/-- If all alphabet symbols occur once, a constant prediction has the
same mismatch count for every predicted symbol. -/
theorem balanced_copy_cost {Q : Type*} [Fintype Q] [DecidableEq Q] (prediction : Q) :
    (Finset.univ.filter fun symbol => symbol ≠ prediction).card = Fintype.card Q - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ prediction), Finset.card_univ]

end PEqualNP.Research.SparsePadDependence

#print axioms PEqualNP.Research.SparsePadDependence.dependence_excludes_singleton
#print axioms PEqualNP.Research.SparsePadDependence.gain_le_ordered_hits
#print axioms PEqualNP.Research.SparsePadDependence.dependent_columns_gain_bound
#print axioms PEqualNP.Research.SparsePadDependence.balanced_copy_cost
