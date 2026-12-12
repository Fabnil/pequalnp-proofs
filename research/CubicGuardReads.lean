import Mathlib

namespace PEqualNP.Research.CubicGuardReads

/-- Two ordered maps into the same bounded chain cannot between them
change every disjoint adjacent pair beyond their combined rise budget. -/
theorem two_maps_pair_budget (pairs out : ℕ) (f g : ℕ → ℕ)
    (fOrdered : Monotone f) (gOrdered : Monotone g)
    (fFits : ∀ x < 2 * pairs, f x < out)
    (gFits : ∀ x < 2 * pairs, g x < out)
    (covers : ∀ i < pairs, f (2*i) < f (2*i+1) ∨ g (2*i) < g (2*i+1)) :
    pairs ≤ 2 * (out - 1) := by
  by_cases empty : pairs = 0
  · simp [empty]
  have accrued (i : ℕ) (hi : i < pairs) : i + 1 ≤ f (2*i+1) + g (2*i+1) := by
    induction i with
    | zero =>
      rcases covers 0 hi with fRise | gRise
      · omega
      · omega
    | succ i ih =>
      have before := ih (by omega)
      have fMiddle : f (2*i+1) ≤ f (2*(i+1)) := fOrdered (by omega)
      have gMiddle : g (2*i+1) ≤ g (2*(i+1)) := gOrdered (by omega)
      have fLast : f (2*(i+1)) ≤ f (2*(i+1)+1) := fOrdered (by omega)
      have gLast : g (2*(i+1)) ≤ g (2*(i+1)+1) := gOrdered (by omega)
      rcases covers (i+1) hi with fRise | gRise
      · omega
      · omega
  have lower := accrued (pairs-1) (by omega)
  have upperF := fFits (2*(pairs-1)+1) (by omega)
  have upperG := gFits (2*(pairs-1)+1) (by omega)
  omega

/-- Ordered nonconstant blocks use disjoint units of the available
numeric span, even when each block is arbitrarily wide. -/
theorem block_rise_budget (blocks stride out : ℕ) (f : ℕ → ℕ)
    (ordered : Monotone f) (stridePos : 0 < stride)
    (fits : ∀ x < blocks * stride, f x < out)
    (rises : ∀ i < blocks, f (i*stride) < f ((i+1)*stride-1)) :
    blocks ≤ out - 1 := by
  by_cases empty : blocks = 0
  · simp [empty]
  have accrued (i : ℕ) (hi : i < blocks) : i + 1 ≤ f ((i+1)*stride-1) := by
    induction i with
    | zero =>
      have rise := rises 0 hi
      omega
    | succ i ih =>
      have prior := ih (by omega)
      have between := ordered (Nat.sub_le ((i+1)*stride) 1)
      have rise := rises (i+1) hi
      omega
  have nPos : 0 < blocks := by omega
  have endPos : 0 < blocks * stride := Nat.mul_pos nPos stridePos
  have lower := accrued (blocks-1) (by omega)
  rw [show blocks - 1 + 1 = blocks by omega] at lower
  have upper := fits (blocks*stride-1) (by omega)
  omega

def threshold (cut : Fin 5) (x : Fin 4) : Bool :=
  decide (cut.val ≤ x.val)

def affine2 (constant high low : Bool) (x : Fin 4) : Bool :=
  constant ^^ (high && x.val.testBit 1) ^^ (low && x.val.testBit 0)

/-- An affine difference of thresholds that uses the lower of two bits
is exactly the middle half indicator, with both thresholds nonconstant. -/
theorem lower_slope_forces_middle :
    ∀ (d e : Fin 5) (constant high : Bool),
      (∀ x : Fin 4, threshold d x ^^ threshold e x = affine2 constant high true x) →
      high = true ∧ constant = false ∧ ((d = 1 ∧ e = 3) ∨ (d = 3 ∧ e = 1)) := by
  decide

def independentGuard (p r a b u : Bool) : Bool :=
  ((r ^^ a) && u) ^^ (p && a) ^^ (r && (p ^^ true)) ^^ ((p ^^ r) && b)

def middleGuard (r a b u v : Bool) : Bool :=
  (a && !b) ^^ (u && v) ^^ ((!r) && (u ^^ v))

theorem independent_plateaux :
    ∀ (p r u : Bool),
      independentGuard p r false true u = (if r then u else p) ∧
      independentGuard p r true true u = (if r then p else u) ∧
      independentGuard p r true false false = (if r then true else p) := by
  decide

theorem middle_plateaux :
    ∀ (r a u v : Bool),
      middleGuard r a true u v = (if r then u && v else u || v) ∧
      middleGuard r true false false false = true := by
  decide

end PEqualNP.Research.CubicGuardReads

#print axioms PEqualNP.Research.CubicGuardReads.two_maps_pair_budget
#print axioms PEqualNP.Research.CubicGuardReads.block_rise_budget
#print axioms PEqualNP.Research.CubicGuardReads.lower_slope_forces_middle
#print axioms PEqualNP.Research.CubicGuardReads.independent_plateaux
#print axioms PEqualNP.Research.CubicGuardReads.middle_plateaux
