import Mathlib

namespace CubicCarryScheduleObstruction

theorem strict_step_of_alternating_label (values label : Nat → Nat) (length : Nat)
    (hordered : Monotone values)
    (hlabel : ∀ i < length, label (values i) = i % 2) :
    ∀ i, i + 1 < length → values i < values (i + 1) := by
  intro i hi
  have h₀ := hlabel i (by omega)
  have h₁ := hlabel (i + 1) hi
  have hle := hordered (show i ≤ i + 1 by omega)
  by_contra! hnot
  have heq : values i = values (i + 1) := by omega
  rw [heq, h₁] at h₀
  omega

theorem strict_segment_span (values : Nat → Nat) (length : Nat)
    (hsteps : ∀ i, i + 1 < length → values i < values (i + 1))
    (start distance : Nat) (hfit : start + distance < length) :
    values start + distance ≤ values (start + distance) := by
  induction distance with
  | zero => simp
  | succ distance ih =>
    have h := ih (by omega)
    have hnext := hsteps (start + distance) (by omega)
    have hindex : start + distance + 1 = start + (distance + 1) := by omega
    rw [hindex] at hnext
    omega

theorem alternating_capacity (values label : Nat → Nat) (length capacity : Nat)
    (hordered : Monotone values)
    (hlabel : ∀ i < length, label (values i) = i % 2)
    (hbounded : ∀ i < length, values i < capacity) : length ≤ capacity := by
  have hsteps := strict_step_of_alternating_label values label length hordered hlabel
  by_cases hzero : length = 0
  · simp [hzero]
  · have hspan := strict_segment_span values length hsteps 0 (length - 1) (by omega)
    have hlast := hbounded (0 + (length - 1)) (by omega)
    omega

theorem saturated_alternating_identity (values label : Nat → Nat) (length : Nat)
    (hordered : Monotone values)
    (hlabel : ∀ i < length, label (values i) = i % 2)
    (hbounded : ∀ i < length, values i < length) : ∀ i < length, values i = i := by
  intro i hi
  have hsteps := strict_step_of_alternating_label values label length hordered hlabel
  have hfirst := strict_segment_span values length hsteps 0 i (by omega)
  simp only [Nat.zero_add] at hfirst
  have hlast := strict_segment_span values length hsteps i (length - 1 - i) (by omega)
  have hlimit := hbounded (i + (length - 1 - i)) (by omega)
  omega

theorem too_many_carry_slices (prefixBits tailBits : Nat) (hprefix : 3 ≤ prefixBits) :
    4 * 2 ^ tailBits < 2 ^ prefixBits * 2 ^ tailBits := by
  have hpow : 2 ^ 3 ≤ 2 ^ prefixBits := Nat.pow_le_pow_right (by decide) hprefix
  have hfactor : 4 < 2 ^ prefixBits := by omega
  exact Nat.mul_lt_mul_of_pos_right hfactor (by positivity)

def upperHalf (tailSize x : Nat) : Bool := decide (2 * tailSize ≤ x)

theorem four_slices_cannot_extend (tailSize : Nat) (hsize : 0 < tailSize)
    (activeB correction : Bool)
    (inactiveFirst inactiveSecond inactiveLast : Nat)
    (hfirst : inactiveFirst ≤ tailSize)
    (hfirstBit : upperHalf tailSize inactiveFirst = correction)
    (hsecondBit : upperHalf tailSize inactiveSecond = !correction)
    (hlastBit : upperHalf tailSize inactiveLast = correction)
    (hsecond : activeB = true → inactiveSecond ≤ tailSize)
    (hlast : activeB = false → 4 * tailSize - 1 ≤ inactiveLast) : False := by
  have hfirstLow : upperHalf tailSize inactiveFirst = false := by
    simp [upperHalf, show ¬2 * tailSize ≤ inactiveFirst by omega]
  have hz : correction = false := hfirstBit.symm.trans hfirstLow
  cases activeB
  · have hlastHigh : upperHalf tailSize inactiveLast = true := by
      have h := hlast rfl
      simp [upperHalf, show 2 * tailSize ≤ inactiveLast by omega]
    simp [hz, hlastHigh] at hlastBit
  · have hsecondLow : upperHalf tailSize inactiveSecond = false := by
      have h := hsecond rfl
      simp [upperHalf, show ¬2 * tailSize ≤ inactiveSecond by omega]
    simp [hz, hsecondLow] at hsecondBit

#print axioms strict_step_of_alternating_label
#print axioms alternating_capacity
#print axioms saturated_alternating_identity
#print axioms too_many_carry_slices
#print axioms four_slices_cannot_extend

end CubicCarryScheduleObstruction
