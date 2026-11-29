import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import PEqualNP.Defs.ProofComplexity

namespace PnpResearch.PhpRestrictionBudget

open PEqualNP.ProofComplexity

abbrev Cell := Fin 6 × Fin 5

/-- The restriction places one pigeon and sets the other cells in its row or column to false. -/
def fixed (placement : Cell) (lit : Literal Cell) : Bool :=
  if lit.2 then decide (lit.1 = placement)
  else decide (lit.1 ≠ placement ∧
    (lit.1.1 = placement.1 ∨ lit.1.2 = placement.2))

def hit (placement : Cell) (C : Clause Cell) : Bool :=
  decide (∃ lit ∈ C, fixed placement lit = true)

def falsifyingPlacements (target : Cell) : Finset Cell :=
  Finset.univ.filter fun q => fixed q (target, false) = true

def negativeMultiplicity (target literalCell : Cell) : ℕ :=
  if literalCell = target then 9 else if literalCell.1 = target.1 then 3
  else if literalCell.2 = target.2 then 4 else 2

theorem card_falsifyingPlacements : ∀ target : Cell, (falsifyingPlacements target).card = 9 := by
  decide +kernel

/-- The number of restrictions that kill the target unit and satisfy the given negative literal. -/
theorem card_joint_placements : ∀ target literalCell : Cell,
    ((falsifyingPlacements target).filter
      fun q => fixed q (literalCell, false) = true).card =
    negativeMultiplicity target literalCell := by
  decide +kernel

def negativeWeight (target : Cell) (C : Clause Cell) : ℕ :=
  (C.filter fun lit => lit.2 = false).sup fun lit => negativeMultiplicity target lit.1

private theorem weight_le_hitCount (target : Cell) (C : Clause Cell) :
    negativeWeight target C ≤
      ((falsifyingPlacements target).filter fun q => hit q C = true).card := by
  apply Finset.sup_le
  rintro ⟨v, sign⟩ hl
  obtain ⟨mem, hsign⟩ := Finset.mem_filter.mp hl
  change sign = false at hsign
  subst sign
  rw [← card_joint_placements target v]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨inScope, holds⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨inScope, decide_eq_true ⟨(v, false), mem, holds⟩⟩

private theorem count_cons {A : Type*} (p : A → Bool) (a : A) (tail : List A) :
    (a :: tail).countP p = (if p a = true then 1 else 0) + tail.countP p := by
  cases h : p a <;> simp [h, Nat.add_comm]

private theorem summed_weights_le (target : Cell) (older : List (Clause Cell)) :
    (older.map (negativeWeight target)).sum ≤
      ∑ q ∈ falsifyingPlacements target, older.countP (hit q) := by
  induction older with
  | nil => simp
  | cons C tail ih =>
    simp only [List.map_cons, List.sum_cons, count_cons, Finset.sum_add_distrib]
    apply Nat.add_le_add _ ih
    rw [← Finset.card_filter]
    exact weight_le_hitCount target C

/-- If each projection may discard at most `quota` steps, the older negative literals
have a total weight of at most nine times the quota. Repeated clauses are counted by position. -/
theorem weighted_history_bound (target : Cell) (older : List (Clause Cell)) (quota : ℕ)
    (perPlacement : ∀ q, fixed q (target, false) = true → older.countP (hit q) ≤ quota) :
    (older.map (negativeWeight target)).sum ≤ 9 * quota := by
  calc
    _ ≤ ∑ q ∈ falsifyingPlacements target, older.countP (hit q) :=
      summed_weights_le target older
    _ ≤ ∑ _ ∈ falsifyingPlacements target, quota :=
      Finset.sum_le_sum fun q hq => perPlacement q (Finset.mem_filter.mp hq).2
    _ = _ := by simp [card_falsifyingPlacements]

def hasNegative (C : Clause Cell) : Bool :=
  decide (∃ lit ∈ C, lit.2 = false)

private theorem two_le_multiplicity (target v : Cell) : 2 ≤ negativeMultiplicity target v := by
  unfold negativeMultiplicity
  split_ifs <;> decide

private theorem two_le_weight_of_negative {target : Cell} {C : Clause Cell}
    (h : hasNegative C = true) : 2 ≤ negativeWeight target C := by
  obtain ⟨lit, hm, hs⟩ := of_decide_eq_true h
  exact (two_le_multiplicity target lit.1).trans
    (Finset.le_sup (f := fun lit : Literal Cell => negativeMultiplicity target lit.1)
      (Finset.mem_filter.mpr ⟨hm, hs⟩))

private theorem count_negative_le_weight (target : Cell) (older : List (Clause Cell)) :
    2 * older.countP hasNegative ≤ (older.map (negativeWeight target)).sum := by
  induction older with
  | nil => simp
  | cons C tail ih =>
    simp only [List.map_cons, List.sum_cons, count_cons, Nat.mul_add]
    apply Nat.add_le_add _ ih
    split_ifs with h
    · simpa using (two_le_weight_of_negative (target := target) h)
    · simp

/-- Each older clause containing a negative literal is counted at least twice. -/
theorem negative_history_bound (target : Cell) (older : List (Clause Cell)) (quota : ℕ)
    (perPlacement : ∀ q, fixed q (target, false) = true → older.countP (hit q) ≤ quota) :
    2 * older.countP hasNegative ≤ 9 * quota :=
  (count_negative_le_weight target older).trans (weighted_history_bound target older quota perPlacement)

end PnpResearch.PhpRestrictionBudget

#print axioms PnpResearch.PhpRestrictionBudget.weighted_history_bound
#print axioms PnpResearch.PhpRestrictionBudget.negative_history_bound
