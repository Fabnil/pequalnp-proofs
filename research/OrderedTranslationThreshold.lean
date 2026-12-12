import Mathlib

namespace PEqualNP.Research.OrderedTranslationThreshold

def plateauDown (cut size x : ℤ) : ℤ :=
  x - min size (max 0 (x - cut))

def plateauUp (cut size x : ℤ) : ℤ :=
  x + min size (max 0 (cut - x))

def deleteEdge (cut x : ℤ) : ℤ :=
  if cut < x then x - 1 else x

/-- A plateau is a nondecreasing contraction on the integer line. -/
theorem plateauDown_distance (cut size x y : ℤ) (hxy : x ≤ y) :
    0 ≤ plateauDown cut size y - plateauDown cut size x ∧
      plateauDown cut size y - plateauDown cut size x ≤ y - x := by
  unfold plateauDown
  omega

theorem plateauUp_distance (cut size x y : ℤ) (hxy : x ≤ y) :
    0 ≤ plateauUp cut size y - plateauUp cut size x ∧
      plateauUp cut size y - plateauUp cut size x ≤ y - x := by
  unfold plateauUp
  omega

/-- Translate by the child contributions, descend by a conditional
plateau, and subtract the same contributions again. -/
theorem downward_threshold (x lo hi size scale count threshold : ℤ)
    (hx : lo ≤ x ∧ x ≤ hi) (hsize : 0 ≤ size) (hs : hi - lo + size ≤ scale) :
    plateauDown (hi + (threshold - 1) * scale) size (x + count * scale) -
      count * scale = x - if threshold ≤ count then size else 0 := by
  have hs0 : 0 ≤ scale := by omega
  by_cases hc : threshold ≤ count
  · have ht : threshold * scale ≤ count * scale := mul_le_mul_of_nonneg_right hc hs0
    have he : (threshold - 1) * scale = threshold * scale - scale := by ring
    have hgap : size ≤ x + count * scale - (hi + (threshold - 1) * scale) := by
      rw [he]
      omega
    simp [plateauDown, hc, min_eq_left (hgap.trans (le_max_right _ _))]
    ring
  · have ht : count * scale ≤ (threshold - 1) * scale :=
      mul_le_mul_of_nonneg_right (by omega) hs0
    have hgap : x + count * scale - (hi + (threshold - 1) * scale) ≤ 0 := by omega
    simp [plateauDown, hc, max_eq_left hgap, min_eq_right hsize]

/-- The threshold identity with its plateau written out. -/
theorem downward_threshold_explicit (x lo hi size scale count threshold : ℤ)
    (hx : lo ≤ x ∧ x ≤ hi) (hsize : 0 ≤ size) (hs : hi - lo + size ≤ scale) :
    x + count * scale -
      min size (max 0 (x + count * scale - (hi + (threshold - 1) * scale))) -
      count * scale = x - (if threshold ≤ count then size else 0) := by
  exact downward_threshold x lo hi size scale count threshold hx hsize hs

/-- The opposite orientation implements an upward conditional translation. -/
theorem upward_threshold (x lo hi size scale count threshold : ℤ)
    (hx : lo ≤ x ∧ x ≤ hi) (hsize : 0 ≤ size) (hs : hi - lo + size ≤ scale) :
    plateauUp (lo - (threshold - 1) * scale) size (x - count * scale) +
      count * scale = x + if threshold ≤ count then size else 0 := by
  have hd := downward_threshold (-x) (-hi) (-lo) size scale count threshold
    (by omega) hsize (by omega)
  unfold plateauDown at hd
  unfold plateauUp
  have hgap : -x + count * scale - (-lo + (threshold - 1) * scale) =
      lo - (threshold - 1) * scale - (x - count * scale) := by ring
  rw [hgap] at hd
  linarith

/-- Iterating one deletion builds any integral plateau at that edge. -/
theorem iterate_deleteEdge (cut x : ℤ) (size : ℕ) :
    (deleteEdge cut)^[size] x = plateauDown cut size x := by
  induction size with
  | zero => simp [plateauDown]
  | succ size ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold deleteEdge plateauDown
    simp only [Nat.cast_succ]
    split_ifs <;> omega

/-- A shift and its inverse position a fixed deletion at any chosen edge. -/
theorem conjugate_plateauDown (fixedCut cut size x : ℤ) :
    plateauDown fixedCut size (x + (fixedCut - cut)) - (fixedCut - cut) =
      plateauDown cut size x := by
  unfold plateauDown
  have h : x + (fixedCut - cut) - fixedCut = x - cut := by ring
  rw [h]
  ring

theorem plateauUp_as_down (cut size x : ℤ) (hsize : 0 ≤ size) :
    plateauUp cut size x = plateauDown (cut - size) size x + size := by
  unfold plateauUp plateauDown
  omega

/-- One complete probe block transports both adjacent anchors to themselves. -/
theorem anchors_fixed (a : ℤ) (truth : Bool) (lift sink : ℤ → ℤ)
    (up : ∀ x, a - 1 ≤ x → x ≤ a → lift x = x + if truth then 1 else 0)
    (down : ∀ x, a - 1 ≤ x → x ≤ a + 1 → sink x = x - if truth then 1 else 0) :
    sink (lift (a - 1)) = a - 1 ∧ sink (lift a) = a := by
  have step_nonnegative : 0 ≤ (if truth then 1 else 0 : ℤ) := by
    cases truth <;> decide
  have step_le_one : (if truth then 1 else 0 : ℤ) ≤ 1 := by
    cases truth <;> decide
  constructor
  · rw [up (a - 1) (by omega) (by omega), down _ (by omega) (by omega)]
    omega
  · rw [up a (by omega) (by omega), down _ (by omega) (by omega)]
    omega

end PEqualNP.Research.OrderedTranslationThreshold

#print axioms PEqualNP.Research.OrderedTranslationThreshold.plateauDown_distance
#print axioms PEqualNP.Research.OrderedTranslationThreshold.plateauUp_distance
#print axioms PEqualNP.Research.OrderedTranslationThreshold.downward_threshold
#print axioms PEqualNP.Research.OrderedTranslationThreshold.downward_threshold_explicit
#print axioms PEqualNP.Research.OrderedTranslationThreshold.upward_threshold
#print axioms PEqualNP.Research.OrderedTranslationThreshold.iterate_deleteEdge
#print axioms PEqualNP.Research.OrderedTranslationThreshold.conjugate_plateauDown
#print axioms PEqualNP.Research.OrderedTranslationThreshold.plateauUp_as_down
#print axioms PEqualNP.Research.OrderedTranslationThreshold.anchors_fixed
