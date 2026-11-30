import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace PEqualNP.ResolutionCover.BalancedSlice

open scoped BigOperators

variable {V : Type*} [Fintype V]

private theorem sum_binary_weights (w : V → ℝ) (binary : ∀ v, w v = 1 ∨ w v = 2) :
    (∑ v, w v) = (Fintype.card V : ℝ) +
      ((Finset.univ.filter (fun v => w v = 2)).card : ℝ) := by
  classical
  calc
    _ = ∑ v, ((1:ℝ) + if w v = 2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases binary v with one | two
      · norm_num [one]
      · norm_num [two]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp

/-- Match the high input on all read positions using equally many promotions
and demotions. The number of promotions is at most the size of the read set. -/
theorem exists_repaired_binary_weights (high low : V → ℝ) (S : Finset V)
    (rangeH : ∀ v, high v = 1 ∨ high v = 2) (rangeL : ∀ v, low v = 1 ∨ low v = 2)
    (same : (∑ v, high v) = ∑ v, low v) :
    ∃ w : V → ℝ, (∀ v, w v = 1 ∨ w v = 2) ∧
      (∑ v, w v) = (∑ v, low v) ∧
      (∀ v ∈ S, w v = high v) ∧
      (Finset.univ.filter (fun v => low v = 1 ∧ w v = 2)).card ≤ S.card := by
  classical
  let A : Finset V := Finset.univ.filter (fun v => high v = 2)
  let B : Finset V := Finset.univ.filter (fun v => low v = 2)
  have totalA : (∑ v, high v) = (Fintype.card V : ℝ) + (A.card : ℝ) :=
    sum_binary_weights high rangeH
  have totalB : (∑ v, low v) = (Fintype.card V : ℝ) + (B.card : ℝ) :=
    sum_binary_weights low rangeL
  have equalReal : (A.card : ℝ) = (B.card : ℝ) :=
    add_left_cancel (totalA.symm.trans (same.trans totalB))
  have equal : A.card = B.card := by exact_mod_cast equalReal
  have differences : (A \ B).card = (B \ A).card := Finset.card_sdiff_comm equal
  let needP := S ∩ (A \ B)
  let needQ := S ∩ (B \ A)
  let k := max needP.card needQ.card
  have pContained : needP ⊆ A \ B := Finset.inter_subset_right
  have qContained : needQ ⊆ B \ A := Finset.inter_subset_right
  have pBound := Finset.card_le_card pContained
  have qBound := Finset.card_le_card qContained
  have roomP : k ≤ (A \ B).card := max_le pBound (qBound.trans_eq differences.symm)
  have roomQ : k ≤ (B \ A).card := max_le (pBound.trans_eq differences) qBound
  have budget : k ≤ S.card :=
    max_le (Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_left)
  have pTake : needP.card ≤ k := le_max_left _ _
  have qTake : needQ.card ≤ k := le_max_right _ _
  obtain ⟨P,haveP,withinP,countP⟩ := Finset.exists_subsuperset_card_eq pContained pTake roomP
  obtain ⟨Q,haveQ,withinQ,countQ⟩ := Finset.exists_subsuperset_card_eq qContained qTake roomQ
  let C := (B \ Q) ∪ P
  have qOld : Q ⊆ B := fun _ removed => (Finset.mem_sdiff.mp (withinQ removed)).1
  have disjoint : Disjoint (B \ Q) P := by
    apply Finset.disjoint_left.mpr
    intro v left right
    exact (Finset.mem_sdiff.mp (withinP right)).2 (Finset.mem_sdiff.mp left).1
  have count : C.card = B.card := by
    change ((B \ Q) ∪ P).card = B.card
    rw [Finset.card_union_of_disjoint disjoint, countP, ← countQ]
    exact Finset.card_sdiff_add_card_eq_card qOld
  have sameHeavy (v : V) (onRead : v ∈ S) : v ∈ C ↔ v ∈ A := by
    change v ∈ (B \ Q) ∪ P ↔ _
    constructor
    · intro member
      rcases Finset.mem_union.mp member with kept | added
      · obtain ⟨before,notRemoved⟩ := Finset.mem_sdiff.mp kept
        by_contra absent
        exact notRemoved (haveQ (Finset.mem_inter.mpr ⟨onRead,Finset.mem_sdiff.mpr ⟨before,absent⟩⟩))
      · exact (Finset.mem_sdiff.mp (withinP added)).1
    · intro wanted
      apply Finset.mem_union.mpr
      by_cases before : v ∈ B
      · have notRemoved : v ∉ Q := fun removed => (Finset.mem_sdiff.mp (withinQ removed)).2 wanted
        exact .inl (Finset.mem_sdiff.mpr ⟨before,notRemoved⟩)
      · exact .inr (haveP (Finset.mem_inter.mpr ⟨onRead,Finset.mem_sdiff.mpr ⟨wanted,before⟩⟩))
  let w (v : V) : ℝ := if v ∈ C then 2 else 1
  have rangeW (v : V) : w v = 1 ∨ w v = 2 := by
    by_cases member : v ∈ C <;> simp [w,member]
  have memW (v : V) : w v = 2 ↔ v ∈ C := by
    by_cases member : v ∈ C <;> simp [w,member]
  have memA (v : V) : v ∈ A ↔ high v = 2 := by simp [A]
  have heavy : Finset.univ.filter (fun v => w v = 2) = C := by
    ext v
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using memW v
  refine ⟨w,rangeW,?_,?_,?_⟩
  · rw [sum_binary_weights w rangeW,heavy,count]
    exact totalB.symm
  · intro v onRead
    by_cases isHeavy : high v = 2
    · exact ((memW v).mpr ((sameHeavy v onRead).mpr ((memA v).mpr isHeavy))).trans isHeavy.symm
    · have oldOne := (rangeH v).resolve_right isHeavy
      have nowOne := (rangeW v).resolve_right
        (fun two => isHeavy ((memA v).mp ((sameHeavy v onRead).mp ((memW v).mp two))))
      exact nowOne.trans oldOne.symm
  · have subset : Finset.univ.filter (fun v => low v = 1 ∧ w v = 2) ⊆ P := by
      intro v member
      obtain ⟨lowOne,wTwo⟩ := (Finset.mem_filter.mp member).2
      have absent : v ∉ B := by simp [B,lowOne]
      have inC : v ∈ (B \ Q) ∪ P := (memW v).mp wTwo
      rcases Finset.mem_union.mp inC with kept | added
      · exact (absent (Finset.mem_sdiff.mp kept).1).elim
      · exact added
    exact (Finset.card_le_card subset).trans (by rw [countP]; exact budget)

end PEqualNP.ResolutionCover.BalancedSlice
