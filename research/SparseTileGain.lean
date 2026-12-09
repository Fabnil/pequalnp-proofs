import SparsePadDependence

namespace PEqualNP.Research.SparseTileGain

open SparsePadDependence

private theorem offDiag_card_int {R : Type*} [DecidableEq R] (rows : Finset R) :
    (rows.offDiag.card : ℤ) = (rows.card : ℤ) * ((rows.card : ℤ) - 1) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-- A relation can spend gain only on pairs of rows sharing a tile. -/
theorem dependent_tile_gain_bound
    {R C T K : Type*} [DecidableEq R] [DecidableEq C] [DecidableEq T]
    [Field K] [DecidableEq K]
    (rows : Finset R) (cols : Finset C) (tile : R → T)
    (coefficient : R → K) (entry : R → C → K) (target : R → C → Bool)
    (nonzero : ∀ i ∈ rows, coefficient i ≠ 0)
    (relation : ∀ j ∈ cols, ∑ i ∈ rows, coefficient i * entry i j = 0)
    (codegree : ∀ p ∈ rows.offDiag,
      (cols.filter fun j => target p.1 j = true ∧ target p.2 j = true).card ≤
        if tile p.1 = tile p.2 then 1 else 0) :
    let active := fun j => (rows.filter fun i => entry i j ≠ 0).card
    let hits := fun j => (rows.filter fun i => entry i j ≠ 0 ∧ target i j = true).card
    (∑ j ∈ cols, (2 * (hits j : ℤ) - (active j : ℤ))) ≤
      ((rows.offDiag.filter fun p => tile p.1 = tile p.2).card : ℤ) := by
  let hitRows := fun j => rows.filter (fun i => entry i j ≠ 0 ∧ target i j = true)
  let hitPair := fun (p : R × R) j =>
    entry p.1 j ≠ 0 ∧ target p.1 j = true ∧ entry p.2 j ≠ 0 ∧ target p.2 j = true
  have rowPairs (j : C) :
      (hitRows j).offDiag = rows.offDiag.filter (fun p => hitPair p j) := by
    ext p
    simp only [hitRows, hitPair, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  calc
    _ ≤ ∑ j ∈ cols, (((hitRows j).card : ℤ) * ((hitRows j).card - 1)) :=
      dependent_columns_gain_bound rows cols coefficient entry target nonzero relation
    _ = ∑ j ∈ cols, ∑ p ∈ rows.offDiag, if hitPair p j then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro j member
      rw [← offDiag_card_int, rowPairs, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    _ = ∑ p ∈ rows.offDiag, ((cols.filter fun j => hitPair p j).card : ℤ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p member
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    _ ≤ ∑ p ∈ rows.offDiag, if tile p.1 = tile p.2 then (1 : ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro p member
      have subset : (cols.filter fun j => hitPair p j) ⊆
          cols.filter (fun j => target p.1 j = true ∧ target p.2 j = true) := by
        intro j h
        obtain ⟨belongs, _, left, _, right⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨belongs, left, right⟩
      have bound := (Finset.card_le_card subset).trans (codegree p member)
      split_ifs with same
      · rw [ite_eq_left same] at bound
        exact_mod_cast bound
      · rw [ite_eq_right same] at bound
        exact_mod_cast bound
    _ = _ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp

/-- A cap on each tile gives a linear score bound in the size of the relation. -/
theorem same_tile_pairs_le_quota
    {R T : Type*} [DecidableEq R] [DecidableEq T]
    (rows : Finset R) (tile : R → T) (cap : ℕ)
    (quota : ∀ i ∈ rows, (rows.filter fun j => tile j = tile i).card ≤ cap) :
    (rows.offDiag.filter fun p => tile p.1 = tile p.2).card ≤ rows.card * (cap - 1) := by
  let pairs := rows.offDiag.filter fun p => tile p.1 = tile p.2
  have first_mem : ∀ p ∈ pairs, p.1 ∈ rows := by
    intro p belongs
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp belongs).1).1
  change pairs.card ≤ rows.card * (cap - 1)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := rows) first_mem]
  calc
    _ ≤ ∑ i ∈ rows, (cap - 1) := by
      apply Finset.sum_le_sum
      intro i member
      let same := rows.filter fun j => tile j = tile i
      let embed : R ↪ R × R := ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩
      have fiber :
          pairs.filter (fun p => p.1 = i) = (same.erase i).map embed := by
        ext p
        obtain ⟨u,v⟩ := p
        simp only [pairs, same, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_map,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨⟨h_u, h_v, diff⟩, sameTile⟩, rfl⟩
          exact ⟨v, ⟨Ne.symm diff, h_v, sameTile.symm⟩, rfl⟩
        · rintro ⟨j, ⟨diff, h_j, sameTile⟩, eq⟩
          change (i, j) = (u,v) at eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
          exact ⟨⟨⟨member, h_j, Ne.symm diff⟩, sameTile.symm⟩, rfl⟩
      have in_same : i ∈ same := Finset.mem_filter.mpr ⟨member, rfl⟩
      rw [fiber, Finset.card_map, Finset.card_erase_of_mem in_same]
      exact Nat.sub_le_sub_right (quota i member) 1
    _ = _ := by simp

/-- For a tile quota, a relation cannot have strictly more than the
corresponding support gain on every row. -/
theorem dependent_tile_gain_le_quota
    {R C T K : Type*} [DecidableEq R] [DecidableEq C] [DecidableEq T]
    [Field K] [DecidableEq K]
    (rows : Finset R) (cols : Finset C) (tile : R → T) (cap : ℕ)
    (coefficient : R → K) (entry : R → C → K) (target : R → C → Bool)
    (nonzero : ∀ i ∈ rows, coefficient i ≠ 0)
    (relation : ∀ j ∈ cols, ∑ i ∈ rows, coefficient i * entry i j = 0)
    (codegree : ∀ p ∈ rows.offDiag,
      (cols.filter fun j => target p.1 j = true ∧ target p.2 j = true).card ≤
        if tile p.1 = tile p.2 then 1 else 0)
    (quota : ∀ i ∈ rows, (rows.filter fun j => tile j = tile i).card ≤ cap) :
    let active := fun j => (rows.filter fun i => entry i j ≠ 0).card
    let hits := fun j => (rows.filter fun i => entry i j ≠ 0 ∧ target i j = true).card
    (∑ j ∈ cols, (2 * (hits j : ℤ) - (active j : ℤ))) ≤
      (↑(rows.card * (cap - 1)) : ℤ) := by
  dsimp only
  refine (dependent_tile_gain_bound rows cols tile coefficient entry target
    nonzero relation codegree).trans ?_
  exact_mod_cast same_tile_pairs_le_quota rows tile cap quota

end PEqualNP.Research.SparseTileGain

#print axioms PEqualNP.Research.SparseTileGain.dependent_tile_gain_bound
#print axioms PEqualNP.Research.SparseTileGain.same_tile_pairs_le_quota
#print axioms PEqualNP.Research.SparseTileGain.dependent_tile_gain_le_quota
