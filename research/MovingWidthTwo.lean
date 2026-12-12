import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.MovingWidthTwo

private def rowValue {I : Type*} {m : ℕ}
    (up : I → Fin m) (low high : I → Bool) (raw : I × Bool) :
    Fin m × Bool :=
  (up raw.1, if raw.2 then high raw.1 else low raw.1)

/-- If one active raw up is chosen per possible higher output prefix,
the chosen prefixes exhaust the higher outputs in order. -/
theorem activePrefixOrdinal {I : Type*} [LinearOrder I] {m : ℕ}
    (up : I → Fin m) (low high : I → Bool)
    (monotonePrefix : Monotone up)
    (separate : ∀ a b, a < b → up a = up b → high a ≤ low b)
    (active : Fin m → I) (activeOrder : StrictMono active)
    (flips : ∀ q, low (active q) = false ∧ high (active q) = true) :
    (fun q => up (active q)) = id := by
  apply StrictMono.eq_id
  intro q r hqr
  refine lt_of_le_of_ne (monotonePrefix (activeOrder hqr).le) ?_
  intro equal
  have clash := separate (active q) (active r) (activeOrder hqr) equal
  rw [(flips q).2, (flips r).1] at clash
  exact (by decide : ¬ ((true : Bool) ≤ false)) clash

/-- An inactive pair and saturated ordered active pairs force a triple fibre. -/
theorem inactivePairHasThirdPreimage {I : Type*} [LinearOrder I] {m : ℕ}
    (up : I → Fin m) (low high : I → Bool)
    (monotonePrefix : Monotone up)
    (separate : ∀ a b, a < b → up a = up b → high a ≤ low b)
    (active : Fin m → I) (activeOrder : StrictMono active)
    (flips : ∀ q, low (active q) = false ∧ high (active q) = true)
    (i : I) (inactive : low i = high i) :
    ∃ a b c : I × Bool, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      rowValue up low high a = rowValue up low high b ∧
      rowValue up low high a = rowValue up low high c := by
  let q := up i
  have ordinal := congrFun
    (activePrefixOrdinal up low high monotonePrefix separate active activeOrder flips) q
  have distinct : i ≠ active q := by
    intro equal
    rw [equal, (flips q).1, (flips q).2] at inactive
    exact Bool.noConfusion inactive
  refine ⟨(i, false), (i, true), (active q, low i), by simp, ?_, ?_, ?_, ?_⟩
  · exact fun h => distinct (congrArg Prod.fst h)
  · exact fun h => distinct (congrArg Prod.fst h)
  · simp [rowValue, inactive]
  · cases h : low i <;> simp [rowValue, ordinal, q, h, (flips q).1, (flips q).2]

/-- An involution pairing each zero with a nonzero makes the nonzeros a half-support. -/
theorem supportAtLeastHalf {α β : Type*} [Fintype α] [DecidableEq β] [Zero β]
    (f : α → β) (flip : α → α) (involution : Function.Involutive flip)
    (escapes : ∀ a, f a = 0 → f (flip a) ≠ 0) :
    Fintype.card α ≤ 2 * (Finset.univ.filter fun a => f a ≠ 0).card := by
  classical
  let yes := Finset.univ.filter fun a => f a ≠ 0
  let no := Finset.univ.filter fun a => f a = 0
  have leSupport : no.card ≤ yes.card := by
    refine Finset.card_le_card_of_injOn flip ?_ involution.injective.injOn
    intro a ha
    have hz : f a = 0 := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, escapes a hz⟩
  have partition : no.card + yes.card = Fintype.card α := by
    simpa [no, yes] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun a => f a = 0)
  change Fintype.card α ≤ 2 * yes.card
  omega

/-- At most two disjoint half-supports fit in a nonempty clock space. -/
theorem atMostTwoHalfSupports {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (cuts : Finset β) (support : β → Finset α)
    (sizes : ∀ b ∈ cuts, Fintype.card α ≤ 2 * (support b).card)
    (separate : (cuts : Set β).PairwiseDisjoint support) :
    cuts.card ≤ 2 := by
  classical
  have sumSizes := Finset.sum_le_sum sizes
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_biUnion separate] at sumSizes
  have fit := Nat.mul_le_mul_left 2 (Finset.card_le_univ (cuts.biUnion support))
  exact Nat.le_of_mul_le_mul_right (sumSizes.trans fit) Fintype.card_pos

private def firstLetter : Fin 8 → Fin 8 :=
  ![0, 0, 2, 2, 2, 2, 6, 6]

private def secondLetter : Fin 8 → Fin 8 :=
  ![0, 1, 1, 3, 4, 5, 5, 7]

/-- Two ordered letters using opposite pair boundaries have no shared width-two partition. -/
theorem alternatingPairWitness :
    Monotone firstLetter ∧ Monotone secondLetter ∧
    (∀ a b : Fin 8, a.val / 2 = b.val / 2 →
        (firstLetter a).val / 2 = (firstLetter b).val / 2) ∧
    (∀ a b : Fin 8, a.val / 4 = b.val / 4 →
        (secondLetter a).val / 4 = (secondLetter b).val / 4) ∧
    (firstLetter 4).val / 4 ≠ (firstLetter 6).val / 4 ∧
    (secondLetter 2).val / 2 ≠ (secondLetter 3).val / 2 := by
  unfold Monotone
  decide

end PEqualNP.Research.MovingWidthTwo

#print axioms PEqualNP.Research.MovingWidthTwo.activePrefixOrdinal
#print axioms PEqualNP.Research.MovingWidthTwo.inactivePairHasThirdPreimage
#print axioms PEqualNP.Research.MovingWidthTwo.supportAtLeastHalf
#print axioms PEqualNP.Research.MovingWidthTwo.atMostTwoHalfSupports

#print axioms PEqualNP.Research.MovingWidthTwo.alternatingPairWitness
