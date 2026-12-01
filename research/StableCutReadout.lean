import ParityCutQueryTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.ResolutionCover.SliceComparator

variable {W S n : ℕ}

private theorem exists_mutually_unrecorded (left right : Fin W → Finset (Fin W))
    (leftSize : ∀ i, (left i).card ≤ S) (rightSize : ∀ i, (right i).card ≤ S)
    (large : 2*S < W) :
    ∃ i j, j ∉ left i ∧ i ∉ right j := by
  classical
  let L (i : Fin W) : Finset (Fin W × Fin W) := (left i).image fun j => (i,j)
  let R (j : Fin W) : Finset (Fin W × Fin W) := (right j).image fun i => (i,j)
  let A := Finset.univ.biUnion L
  let B := Finset.univ.biUnion R
  have leftBound : A.card ≤ W*S := by
    have each (i : Fin W) (_ : i ∈ (Finset.univ : Finset (Fin W))) : (L i).card ≤ S :=
      Finset.card_image_le.trans (leftSize i)
    simpa only [A,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_biUnion_le_card_mul _ L S each)
  have rightBound : B.card ≤ W*S := by
    have each (j : Fin W) (_ : j ∈ (Finset.univ : Finset (Fin W))) : (R j).card ≤ S :=
      Finset.card_image_le.trans (rightSize j)
    simpa only [B,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_biUnion_le_card_mul _ R S each)
  by_contra! impossible
  have covered : (Finset.univ : Finset (Fin W × Fin W)) ⊆ A ∪ B := by
    rintro ⟨i,j⟩ _
    apply Finset.mem_union.mpr
    by_cases hit : j ∈ left i
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨j,hit,rfl⟩⟩)
    · have saved : i ∈ right j := impossible i j hit
      exact Or.inr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,Finset.mem_image.mpr ⟨i,saved,rfl⟩⟩)
  have total : W*W ≤ (A ∪ B).card := by
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_card covered
  have bound : W*W ≤ W*(2*S) := by
    calc
      _ ≤ (A ∪ B).card := total
      _ ≤ A.card+B.card := Finset.card_union_le A B
      _ ≤ W*S+W*S := Nat.add_le_add leftBound rightBound
      _ = W*(2*S) := by ring
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_left large (by omega))

/-- Two opposite forced outcomes cannot both survive adding an
unrecorded witness if the resulting target admits a cut. -/
theorem stable_cut_readout_support_bound
    (left right : Fin W → Finset (Fin W))
    (leftSize : ∀ i, (left i).card ≤ S) (rightSize : ∀ i, (right i).card ≤ S)
    (target : Fin W → Fin W → CutWord n → Bool) (readout : Fin W → Fin W → CutQueryTree n)
    (admissible : ∀ i j, ∃ c, CriticalCut (target i j) c)
    (stableLeft : ∀ i j, j ∉ left i → ∀ c, CriticalCut (target i j) c →
      (readout i j).eval c = true)
    (stableRight : ∀ i j, i ∉ right j → ∀ c, CriticalCut (target i j) c →
      (readout i j).eval c = false) : W ≤ 2*S := by
  by_contra! tooMany
  obtain ⟨i,j,missLeft,missRight⟩ := exists_mutually_unrecorded left right leftSize rightSize tooMany
  obtain ⟨c,valid⟩ := admissible i j
  have yes := stableLeft i j missLeft c valid
  have no := stableRight i j missRight c valid
  exact Bool.noConfusion (yes.symm.trans no)

end PEqualNP.ResolutionCover.SliceComparator
