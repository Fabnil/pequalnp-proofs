import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
open scoped BigOperators in
theorem planeBicliqueCoverCost {n q k : Nat}
    (S : Fin n → Finset (Fin n)) (degree : ∀ l, (S l).card = q + 1)
    (joins : ∀ p r, p ≠ r → ∃! l, p ∈ S l ∧ r ∈ S l)
    (X Y : Fin k → Finset (Fin n))
    (inside : ∀ i p, p ∈ X i → ∀ l, l ∈ Y i → p ∈ S l)
    (cover : ∀ p l, p ∈ S l → ∃ i, p ∈ X i ∧ l ∈ Y i) :
    n * (q + 1) ≤ ∑ i, ((X i).card + (Y i).card) := by
  classical
  let fiber (l : Fin n) : Finset (Fin n × Fin n) := (S l).image fun p => (p, l)
  let E := Finset.univ.biUnion fiber
  have disjoint : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fiber := by
    intro l _ j _ different
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨p, _, left⟩ := Finset.mem_image.mp he
    obtain ⟨r, _, right⟩ := Finset.mem_image.mp hj
    exact different (congrArg Prod.snd (left.trans right.symm))
  have fiberCard (l : Fin n) : (fiber l).card = q + 1 :=
    (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans (degree l)
  have edgeCard : E.card = n * (q + 1) := by
    unfold E
    rw [Finset.card_biUnion disjoint]
    simp [fiberCard]
  let rectangle (i : Fin k) := X i ×ˢ Y i
  have covered : E ⊆ Finset.univ.biUnion rectangle := by
    intro e he
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨i, hx, hy⟩ := cover p l hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_product.mpr ⟨hx, hy⟩⟩
  have rectangleCard (i : Fin k) : (rectangle i).card ≤ (X i).card + (Y i).card := by
    change (X i ×ˢ Y i).card ≤ _
    rw [Finset.card_product]
    by_cases xSmall : (X i).card ≤ 1
    · calc
        (X i).card * (Y i).card ≤ 1 * (Y i).card := Nat.mul_le_mul_right _ xSmall
        _ ≤ (X i).card + (Y i).card := by simp
    · obtain ⟨p, hp, r, hr, distinct⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge xSmall)
      obtain ⟨_, _, unique⟩ := joins p r distinct
      have ySmall : (Y i).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro l j hl hj
        exact (unique l ⟨inside i p hp l hl, inside i r hr l hl⟩).trans
          (unique j ⟨inside i p hp j hj, inside i r hr j hj⟩).symm
      calc
        (X i).card * (Y i).card ≤ (X i).card * 1 := Nat.mul_le_mul_left _ ySmall
        _ ≤ (X i).card + (Y i).card := by simp
  rw [← edgeCard]
  exact (Finset.card_le_card covered).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => rectangleCard i))

#print axioms planeBicliqueCoverCost
