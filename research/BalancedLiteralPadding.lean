import BalancedBinaryCost
import MinPlusZeroTest

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PerfectCover (Triple boardEmbedding)
open scoped BigOperators

private noncomputable def literalAllowed {B D : Finset Triple} (S : Finset Triple)
    (pair : ↥B ↪ ↥S) (x : ↥B → Bool) (t : ↥D) : Bool := by
  classical
  exact if old : t.val ∈ B then x ⟨t.val, old⟩
    else if matched : ∃ u : ↥B, (pair u).val = t.val then !(x (Classical.choose matched))
    else !(decide (t.val ∈ S))

private theorem cmp_literalAllowed {B D : Finset Triple} (S : Finset Triple) (pair : ↥B ↪ ↥S) :
    Cmp ↥B ↥D D.card (literalAllowed S pair) := by
  classical
  have wire (t : ↥D) : Cb ↥B 1 (fun x => literalAllowed S pair x t) := by
    by_cases old : t.val ∈ B
    · refine Cb.congr ((Cb.var (ι := ↥B) ⟨t.val, old⟩).mono (by decide : 0 ≤ 1)) ?_
      intro x
      rw [literalAllowed, dite_eq_left old]
    · by_cases matched : ∃ u : ↥B, (pair u).val = t.val
      · refine Cb.congr (Cb.not (Cb.var (Classical.choose matched))) ?_
        intro x
        rw [literalAllowed, dite_eq_right old, dite_eq_left matched]
      · refine Cb.congr (Cb.const (ι := ↥B) (!(decide (t.val ∈ S)))) ?_
        intro x
        rw [literalAllowed, dite_eq_right old, dite_eq_right matched]
  simpa only [Fintype.card_coe, Nat.mul_one] using Cmp.ofBits wire

private theorem literalAllowed_balanced {B D : Finset Triple} (included : B ⊆ D)
    (S : Finset Triple) (outside : S ⊆ D \ B) (half : S.card = D.card / 2)
    (pair : ↥B ↪ ↥S) (x : ↥B → Bool) : BalancedBinaryCost D (MinPlus.zeroCosts (literalAllowed S pair x)) := by
  classical
  let blocked : Finset ↥B := Finset.univ.filter fun t => x t = false
  let oldRow : ↥B ↪ Triple := Function.Embedding.subtype (· ∈ B)
  let pairedRow : ↥B ↪ Triple := pair.trans (Function.Embedding.subtype (· ∈ S))
  let original := blocked.map oldRow
  let paired := blocked.map pairedRow
  let costly := original ∪ (S \ paired)
  have mapHit (f : ↥B ↪ Triple) (r : Triple) :
      r ∈ blocked.map f ↔ ∃ t : ↥B, x t = false ∧ f t = r := by
    constructor
    · intro hit
      obtain ⟨t, mem, same⟩ := Finset.mem_map.mp hit
      exact ⟨t, (Finset.mem_filter.mp mem).2, same⟩
    · rintro ⟨t, bit, same⟩
      exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit⟩, same⟩
  have origHit (r : Triple) : r ∈ original ↔ ∃ t : ↥B, x t = false ∧ t.val = r := mapHit oldRow r
  have pairHit (r : Triple) : r ∈ paired ↔ ∃ t : ↥B, x t = false ∧ (pair t).val = r := mapHit pairedRow r
  have originalSub : original ⊆ B := by
    intro r hit
    obtain ⟨t, _, rfl⟩ := (origHit r).mp hit
    exact t.property
  have pairedSub : paired ⊆ S := by
    intro r hit
    obtain ⟨t, _, rfl⟩ := (pairHit r).mp hit
    exact (pair t).property
  have costlySub : costly ⊆ D := by
    intro r hit
    rcases Finset.mem_union.mp hit with old | spare
    · exact included (originalSub old)
    · exact (Finset.mem_sdiff.mp (outside (Finset.mem_sdiff.mp spare).1)).1
  have separate : Disjoint original (S \ paired) := Finset.disjoint_left.mpr fun _ old spare =>
    (Finset.mem_sdiff.mp (outside (Finset.mem_sdiff.mp spare).1)).2 (originalSub old)
  have oldCount : original.card = blocked.card := Finset.card_map _
  have pairCount : paired.card = blocked.card := Finset.card_map _
  have exactCount : costly.card = S.card := by
    have enough : blocked.card ≤ S.card := by
      rw [← pairCount]
      exact Finset.card_le_card pairedSub
    change (original ∪ (S \ paired)).card = S.card
    rw [Finset.card_union_of_disjoint separate, oldCount, Finset.card_sdiff_of_subset pairedSub, pairCount]
    omega
  have disallowed (t : ↥D) : literalAllowed S pair x t = false ↔ t.val ∈ costly := by
    change literalAllowed S pair x t = false ↔ t.val ∈ original ∪ (S \ paired)
    rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases old : t.val ∈ B
    · have notSpare : ¬ (t.val ∈ S ∧ t.val ∉ paired) :=
        fun hit => (Finset.mem_sdiff.mp (outside hit.1)).2 old
      rw [literalAllowed, dite_eq_left old, or_iff_left notSpare, origHit]
      constructor
      · intro bit
        exact ⟨⟨t.val, old⟩, bit, rfl⟩
      · rintro ⟨u, bit, same⟩
        exact (Subtype.ext same : u = ⟨t.val, old⟩) ▸ bit
    · have notOriginal : t.val ∉ original := fun hit => old (originalSub hit)
      rw [literalAllowed, dite_eq_right old, or_iff_right notOriginal]
      by_cases matched : ∃ u : ↥B, (pair u).val = t.val
      · rw [dite_eq_left matched]
        let u := Classical.choose matched
        have same : (pair u).val = t.val := Classical.choose_spec matched
        have spare : t.val ∈ S := same ▸ (pair u).property
        have pairedBit : t.val ∈ paired ↔ x u = false := by
          rw [pairHit]
          constructor
          · rintro ⟨v, bit, eq⟩
            have uv : v = u := pair.injective (Subtype.ext (eq.trans same.symm))
            exact uv ▸ bit
          · exact fun bit => ⟨u, bit, same⟩
        change (!(x u)) = false ↔ t.val ∈ S ∧ t.val ∉ paired
        cases bit : x u <;> simp [spare, pairedBit, bit]
      · rw [dite_eq_right matched]
        have notPaired : t.val ∉ paired := by
          intro hit
          obtain ⟨u, _, eq⟩ := (pairHit t.val).mp hit
          exact matched ⟨u, eq⟩
        by_cases spare : t.val ∈ S <;> simp [spare, notPaired]
  refine ⟨fun t => ?_, ?_⟩
  · cases bit : literalAllowed S pair x t <;> simp [MinPlus.zeroCosts, bit]
  · have eval (t : ↥D) : MinPlus.zeroCosts (literalAllowed S pair x) t =
        (if t.val ∈ costly then 1 else 0 : ℝ) := by
      cases bit : literalAllowed S pair x t with
      | false => simp [MinPlus.zeroCosts, bit, (disallowed t).mp bit]
      | true =>
        have no : t.val ∉ costly := fun hit => Bool.noConfusion (bit.symm.trans ((disallowed t).mpr hit))
        simp [MinPlus.zeroCosts, bit, no]
    have filterEq : D.filter (· ∈ costly) = costly := by
      ext t
      exact Finset.mem_filter.trans ⟨And.right, fun hit => ⟨costlySub hit, hit⟩⟩
    calc
      _ = ∑ t : ↥D, (if t.val ∈ costly then 1 else 0 : ℝ) :=
        Finset.sum_congr rfl fun t _ => eval t
      _ = ∑ t ∈ D, (if t ∈ costly then 1 else 0 : ℝ) :=
        Finset.sum_coe_sort D (fun t => (if t ∈ costly then 1 else 0 : ℝ))
      _ = (costly.card : ℝ) := by
        rw [← Finset.sum_filter, filterEq]
        simp
      _ = ((D.card / 2 : ℕ) : ℝ) := by rw [exactCount, half]

/-- Pair each old row with a spare row wired to its complemented bit. Every
pair contributes one unit of cost, as does each unpaired spare row. -/
theorem exists_balanced_literal_padding {B D : Finset Triple} (included : B ⊆ D)
    (S : Finset Triple) (outside : S ⊆ D \ B) (half : S.card = D.card / 2) (room : B.card ≤ S.card) :
    ∃ F : (↥B → Bool) → ↥D → Bool, Cmp ↥B ↥D D.card F ∧
      (∀ x (t : ↥B), F x (boardEmbedding included t) = x t) ∧
      (∀ x (t : ↥D), t.val ∉ B → t.val ∉ S → F x t = true) ∧
      ∀ x, BalancedBinaryCost D (MinPlus.zeroCosts (F x)) := by
  classical
  obtain ⟨pair⟩ : Nonempty (↥B ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using room)
  refine ⟨literalAllowed S pair, cmp_literalAllowed S pair, ?_, ?_,
    literalAllowed_balanced included S outside half pair⟩
  · intro x t
    unfold literalAllowed
    rw [show (boardEmbedding included t).val = t.val from rfl, dite_eq_left t.property]
  · intro x t fresh spare
    have unmatched : ¬ ∃ u : ↥B, (pair u).val = t.val := by
      rintro ⟨u, eq⟩
      exact spare (eq ▸ (pair u).property)
    rw [literalAllowed, dite_eq_right fresh, dite_eq_right unmatched]
    simp [spare]

end PEqualNP.ResolutionCover.RationalSimulation
