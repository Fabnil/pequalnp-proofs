import Mathlib

namespace PEqualNP.Research.OrderedBlockActivity

/-- The lower endpoints inject active raw prefixes in one output fibre into the
positions strictly below the largest next output symbol. -/
theorem activePrefixesInFibre {n width : ℕ}
    (upper : Fin n → ℕ) (lower higher : Fin n → Fin (width + 1))
    (ordered : ∀ a b, a < b → upper a = upper b → higher a ≤ lower b)
    (output : ℕ) :
    (Finset.univ.filter fun a => upper a = output ∧ lower a < higher a).card ≤ width := by
  classical
  calc
    _ ≤ (Finset.range width).card := by
      apply Finset.card_le_card_of_injOn (fun a : Fin n => (lower a).val)
      · intro a active
        have ha := (Finset.mem_filter.mp active).2.2
        have last := (higher a).isLt
        apply Finset.mem_range.mpr
        change (lower a).val < width
        omega
      · intro a activeA b activeB sameLower
        have ha := (Finset.mem_filter.mp activeA).2
        have hb := (Finset.mem_filter.mp activeB).2
        have same : lower a = lower b := Fin.ext sameLower
        rcases lt_trichotomy a b with before | equal | after
        · have separate := ordered a b before (ha.1.trans hb.1.symm)
          exact (ne_of_lt (lt_of_lt_of_le ha.2 separate) same).elim
        · exact equal
        · have separate := ordered b a after (hb.1.trans ha.1.symm)
          exact (ne_of_lt (lt_of_lt_of_le hb.2 separate) same.symm).elim
    _ = width := Finset.card_range width

/-- At the bottom digit of ternary division, adding a unit to an even
prefix contributes exactly the indicator of residue two. -/
theorem evenPrefixThirdJump (high : ℕ) :
    ((((2 * high + 1) / 3) % 2 : ℕ) : ZMod 3) -
        ((((2 * high) / 3) % 2 : ℕ) : ZMod 3) =
      if (2 * high) % 3 = 2 then 1 else 0 := by
  split
  · rename_i hit
    have oldDigit : (2 * high / 3) % 2 = 0 := by omega
    have newDigit : ((2 * high + 1) / 3) % 2 = 1 := by omega
    simp [oldDigit, newDigit]
  · rename_i misses
    have unchanged : (2 * high + 1) / 3 = 2 * high / 3 := by omega
    rw [unchanged, sub_self]

def residueTwo (r : ZMod 3) : ZMod 3 := if r = 2 then 1 else 0

private theorem residueTwoPolynomial : ∀ r : ZMod 3, residueTwo r = 1 - (r - 2) ^ 2 := by
  decide

/-- The ternary comparison needed for a late radix block is not affine in
two freely variable prefix coordinates with nonzero ternary weights. -/
theorem ternaryResidueMixedDifference (base a b : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    residueTwo (base + a + b) - residueTwo (base + a) - residueTwo (base + b) +
      residueTwo base ≠ 0 := by
  simp only [residueTwoPolynomial]
  convert mul_ne_zero (mul_ne_zero (show (-2 : ZMod 3) ≠ 0 by decide) ha) hb using 1
  ring

/-- An affine Boolean face in odd characteristic cannot have two nonzero slopes. -/
theorem affineFaceOneSlope {K : Type*} [Field K] (odd : (2 : K) ≠ 0) (a u v : K)
    (atZero : a = 0 ∨ a = 1) (atLeft : a + u = 0 ∨ a + u = 1)
    (atRight : a + v = 0 ∨ a + v = 1) (atBoth : a + u + v = 0 ∨ a + u + v = 1) :
    u = 0 ∨ v = 0 := by
  by_contra! slopes
  rcases atZero with base | base
  · have left : u = 1 := (show u = 0 ∨ u = 1 by simpa [base] using atLeft).resolve_left slopes.1
    have right : v = 1 := (show v = 0 ∨ v = 1 by simpa [base] using atRight).resolve_left slopes.2
    rcases atBoth with both | both
    · exact odd (by linear_combination both - base - left - right)
    · exact one_ne_zero (by linear_combination both - base - left - right)
  · have left : u = -1 := by
      rcases atLeft with left | left
      · linear_combination left - base
      · exact (slopes.1 (by linear_combination left - base)).elim
    have right : v = -1 := by
      rcases atRight with right | right
      · linear_combination right - base
      · exact (slopes.2 (by linear_combination right - base)).elim
    rcases atBoth with both | both
    · exact one_ne_zero (by linear_combination base + left + right - both)
    · exact odd (by linear_combination base + left + right - both)

/-- The nested polynomial used to detect an active ordered block. -/
def activityPolynomial {K : Type*} [Ring K] : List K → K
  | [] => 0
  | d :: ds => d + (1 - d) * activityPolynomial ds

/-- If an ordered bit comparison has a first unequal coordinate, its difference is one.
The polynomial tests for existence of that coordinate. -/
theorem activityPolynomial_eq_indicator {K : Type*} [Ring K] [DecidableEq K]
    (ds : List K) (firstOne : ∀ d, ds.find? (fun a => a != 0) = some d → d = 1) :
    activityPolynomial ds = if (ds.find? (fun a => a != 0)).isSome then 1 else 0 := by
  induction ds with
  | nil => simp [activityPolynomial]
  | cons d ds ih =>
      by_cases zero : d = 0
      · simpa [activityPolynomial, zero] using ih (by simpa [zero] using firstOne)
      · have one : d = 1 := firstOne d (by simp [zero])
        have unitNonzero : (1 : K) ≠ 0 := by simpa only [one] using zero
        simp [activityPolynomial, one, unitNonzero]

end PEqualNP.Research.OrderedBlockActivity

#print axioms PEqualNP.Research.OrderedBlockActivity.activePrefixesInFibre
#print axioms PEqualNP.Research.OrderedBlockActivity.evenPrefixThirdJump
#print axioms PEqualNP.Research.OrderedBlockActivity.ternaryResidueMixedDifference
#print axioms PEqualNP.Research.OrderedBlockActivity.affineFaceOneSlope
#print axioms PEqualNP.Research.OrderedBlockActivity.activityPolynomial_eq_indicator
