import Mathlib

namespace PEqualNP.Research.OrderedRankRetraction

def shiftLeft (top x : Nat) : Nat := min (x * 2) top

def leftRun (top : Nat) : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => shiftLeft top (leftRun top h x)

def rightRun : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => rightRun h x / 2

theorem leftRun_eq (top h x : Nat) (hx : x ≤ top) :
    leftRun top h x = min (x * 2 ^ h) top := by
  induction h with
  | zero => simp [leftRun, Nat.min_eq_left hx]
  | succ h ih =>
    rw [leftRun, ih, shiftLeft, pow_succ, ← Nat.mul_assoc]
    by_cases hlow : x * 2 ^ h ≤ top
    · rw [Nat.min_eq_left hlow]
    · have htop : top ≤ x * 2 ^ h := by omega
      rw [Nat.min_eq_right htop, Nat.min_eq_right (show top ≤ top * 2 by omega),
        Nat.min_eq_right (show top ≤ x * 2 ^ h * 2 by omega)]

theorem rightRun_eq (h x : Nat) : rightRun h x = x / 2 ^ h := by
  induction h with
  | zero => simp [rightRun]
  | succ h ih => rw [rightRun, ih, Nat.div_div_eq_div_mul, pow_succ]

private theorem multiplySaturateDivide (a d x : Nat) (ha : 0 < a) (hd : 0 < d) :
    min (x * d) (a * d - 1) / d = min x (a - 1) := by
  have hfac : a * d = (a - 1) * d + d := by
    have ha' : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
    calc
      a * d = (a - 1 + 1) * d := by rw [ha']
      _ = (a - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hlow : x < a
  · have hmul := Nat.mul_lt_mul_of_pos_right hlow hd
    rw [Nat.min_eq_left (show x * d ≤ a * d - 1 by omega),
      Nat.min_eq_left (show x ≤ a - 1 by omega)]
    exact Nat.mul_div_cancel _ hd
  · have hmul := Nat.mul_le_mul_right d (show a ≤ x by omega)
    rw [Nat.min_eq_right (show a * d - 1 ≤ x * d by omega),
      Nat.min_eq_right (show a - 1 ≤ x by omega)]
    exact (Nat.div_eq_iff hd).2 (by omega)

/-- Saturating left shifts followed by right shifts clamp to the lower `k` bits. -/
theorem clamp_eq (k h x : Nat) (hx : x < 2 ^ (k + h)) :
    rightRun h (leftRun (2 ^ (k + h) - 1) h x) = min x (2 ^ k - 1) := by
  rw [rightRun_eq, leftRun_eq _ _ _ (by omega), pow_add]
  exact multiplySaturateDivide _ _ _ (by positivity) (by positivity)

def canonical (q : Nat) : Nat := 8 * q + 5

def normalize (x : Nat) : Nat := canonical (x / 8)

def retract (b h x : Nat) : Nat :=
  normalize (rightRun h (leftRun (2 ^ (b + 3 + h) - 1) h x))

theorem retract_eq (b h x : Nat) (hx : x < 2 ^ (b + 3 + h)) :
    retract b h x = canonical (min x (2 ^ (b + 3) - 1) / 8) := by
  rw [retract, clamp_eq (b + 3) h x hx, normalize]

private theorem lowWidth_eq (b : Nat) : 2 ^ (b + 3) = 8 * 2 ^ b := by
  rw [pow_add]
  omega

theorem canonical_in_range (b h q : Nat) (hq : q < 2 ^ b) :
    canonical q < 2 ^ (b + 3 + h) := by
  have hlow : canonical q < 2 ^ (b + 3) := by
    rw [lowWidth_eq, canonical]
    omega
  have hfactor : 1 ≤ 2 ^ h := Nat.succ_le_of_lt (by positivity)
  have hwidth : 2 ^ (b + 3) ≤ 2 ^ (b + 3 + h) := by
    rw [pow_add 2 (b + 3) h]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ (b + 3)) hfactor
  exact hlow.trans_le hwidth

theorem canonical_injective : Function.Injective canonical := by
  intro q r heq
  simp only [canonical] at heq
  omega

theorem retract_fixes_canonical (b h q : Nat) (hq : q < 2 ^ b) :
    retract b h (canonical q) = canonical q := by
  rw [retract_eq b h _ (canonical_in_range b h q hq)]
  have hlow : canonical q ≤ 2 ^ (b + 3) - 1 := by
    rw [lowWidth_eq, canonical]
    omega
  rw [Nat.min_eq_left hlow]
  congr 1
  unfold canonical
  omega

theorem retract_image (b h y : Nat) :
    (∃ x, x < 2 ^ (b + 3 + h) ∧ retract b h x = y) ↔
      ∃ q, q < 2 ^ b ∧ y = canonical q := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [retract_eq b h x hx]
    refine ⟨min x (2 ^ (b + 3) - 1) / 8, ?_, rfl⟩
    have hlow := Nat.min_le_right x (2 ^ (b + 3) - 1)
    rw [lowWidth_eq] at hlow ⊢
    have hpos : 0 < 2 ^ b := by positivity
    omega
  · rintro ⟨q, hq, rfl⟩
    exact ⟨canonical q, canonical_in_range b h q hq, retract_fixes_canonical b h q hq⟩

theorem retract_fixed_iff (b h x : Nat) (hx : x < 2 ^ (b + 3 + h)) :
    retract b h x = x ↔ ∃ q, q < 2 ^ b ∧ x = canonical q := by
  constructor
  · intro hfix
    exact (retract_image b h x).1 ⟨x, hx, hfix⟩
  · rintro ⟨q, hq, rfl⟩
    exact retract_fixes_canonical b h q hq

#print axioms clamp_eq
#print axioms retract_image
#print axioms retract_fixed_iff
#print axioms canonical_injective

end PEqualNP.Research.OrderedRankRetraction
