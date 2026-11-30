import CriticalParityPath

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n k : ℕ}
variable {f : (Fin n → Bool) → Bool} {A B : Fin n → Bool}

theorem ParityReach.le (path : ParityReach f A B) : A ≤ B := by
  induction path with
  | refl => exact le_rfl
  | tail _ step earlier => exact earlier.trans step.1

/-- A path of unit ascents meets every weight between its endpoints. -/
theorem ParityReach.exists_at_weight (path : ParityReach f A B)
    (lower : hammingWeight A ≤ k) (upper : k ≤ hammingWeight B)
    (start : OnParity f A) :
    ∃ Z, hammingWeight Z = k ∧ OnParity f Z ∧ ParityReach f A Z ∧ ParityReach f Z B := by
  induction path with
  | refl =>
    exact ⟨A, le_antisymm lower upper, start, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail Y Z prior edge ih =>
    by_cases within : k ≤ hammingWeight Y
    · obtain ⟨X, weight, parity, initial, remaining⟩ := ih within
      exact ⟨X, weight, parity, initial, remaining.tail edge⟩
    · have weight : hammingWeight Z = k := by have step := edge.2.1; omega
      exact ⟨Z, weight, edge.2.2.2, prior.tail edge, Relation.ReflTransGen.refl⟩

private theorem support_subset (ordered : A ≤ B) :
    (Finset.univ.filter fun i => A i = true) ⊆ (Finset.univ.filter fun i => B i = true) := by
  intro i present
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Bool.le_iff_imp.mp (ordered i)) (Finset.mem_filter.mp present).2⟩

theorem hammingWeight_mono : Monotone (hammingWeight (n := n)) :=
  fun _ _ order => Finset.card_le_card (support_subset order)

theorem eq_of_le_of_hammingWeight_eq (ordered : A ≤ B) (weight : hammingWeight A = hammingWeight B) :
    A = B := by
  have supports := Finset.eq_of_subset_of_card_le (support_subset ordered) weight.ge
  funext i
  have present : i ∈ (Finset.univ.filter fun j => A j = true) ↔
      i ∈ (Finset.univ.filter fun j => B j = true) := by rw [supports]
  exact Bool.eq_iff_iff.mpr (by simpa using present)

/-- A parity-consistent interval contains a unit-step increasing path
between its endpoints. -/
theorem parityReach_of_interval (ordered : A ≤ B)
    (agree : ∀ Z, A ≤ Z → Z ≤ B → OnParity f Z) : ParityReach f A B := by
  obtain ⟨C, ⟨mono, atB, weights⟩, atA⟩ := exists_hammingSaturatedChain_through ordered
  have valid (j : ℕ) (low : hammingWeight A ≤ j) (high : j ≤ hammingWeight B) :
      OnParity f (C j) := by
    apply agree
    · simpa only [atA] using mono low
    · simpa only [atB] using mono high
  have reach (d : ℕ) (within : hammingWeight A+d ≤ hammingWeight B) :
      ParityReach f A (C (hammingWeight A+d)) := by
    induction d with
    | zero =>
      simpa only [Nat.add_zero, atA] using (Relation.ReflTransGen.refl : ParityReach f A A)
    | succ d ih =>
      have earlier : hammingWeight A+d ≤ hammingWeight B := by omega
      apply (ih earlier).tail
      refine ⟨mono (by omega), ?_, valid _ (by omega) earlier, valid _ (by omega) within⟩
      rw [weights _ within, weights _ earlier]
      omega
  have weight := hammingWeight_mono ordered
  have endIndex : hammingWeight A + (hammingWeight B-hammingWeight A) = hammingWeight B := by omega
  simpa only [endIndex, atB] using reach (hammingWeight B-hammingWeight A) (by omega)

end PEqualNP.ResolutionCover.SliceComparator
