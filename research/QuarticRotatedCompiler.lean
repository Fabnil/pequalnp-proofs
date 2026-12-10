import Mathlib

namespace PEqualNP.Research.QuarticRotatedCompiler

/-- `m` is the place value of the carry tap. All raw rows below it are tail. -/
def expanded (m w r b tail : ℕ) : ℕ := 2 * m * (8 * w + r) + m * b + tail

def carryWord (m x : ℕ) : ℕ := x / (2 * m) + (x / m) % 2

theorem carry_word_of_expanded {m w r b tail : ℕ}
    (ht : tail < m) (hb : b < 2) :
    carryWord m (expanded m w r b tail) = 8 * w + r + b := by
  have hm : 0 < m := by omega
  have ha : expanded m w r b tail = tail + (2 * (8 * w + r) + b) * m := by
    unfold expanded
    ring
  have hq : expanded m w r b tail / m = 2 * (8 * w + r) + b := by
    rw [ha, Nat.mul_comm _ m, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ht, zero_add]
  have hu : expanded m w r b tail / (2 * m) = 8 * w + r := by
    rw [Nat.mul_comm 2 m, ← Nat.div_div_eq_div_mul, hq]
    omega
  unfold carryWord
  rw [hq, hu]
  omega

def positivePad (m w : ℕ) : ℕ := 16 * m * w + 8 * m + 2

def negativePad (m w : ℕ) : ℕ := 16 * m * w + (8 * m - 3)

theorem positive_pad_sum {m w : ℕ} (hm : 3 ≤ m) :
    carryWord m (positivePad m w) = 8 * w + 4 := by
  have h : positivePad m w = expanded m w 4 0 2 := by
    unfold positivePad expanded
    ring
  rw [h, carry_word_of_expanded (by omega) (by decide), add_zero]

theorem negative_pad_sum {m w : ℕ} (hm : 3 ≤ m) :
    carryWord m (negativePad m w) = 8 * w + 4 := by
  have h : negativePad m w = expanded m w 3 1 (m - 3) := by
    unfold negativePad expanded
    have hi : 2 * m * (8 * w + 3) = 16 * m * w + 6 * m := by ring
    rw [hi]
    omega
  rw [h, carry_word_of_expanded (by omega) (by decide)]

theorem padded_reflection {m h w : ℕ} (hm : 3 ≤ m) (hw : w < h) :
    (16 * m * h - 1) - positivePad m (h - 1 - w) = negativePad m w := by
  have hw' : w + (h - 1 - w) + 1 = h := by omega
  have ht : 16 * m * w + 16 * m * (h - 1 - w) + 16 * m = 16 * m * h := by
    calc
      _ = 16 * m * (w + (h - 1 - w) + 1) := by ring
      _ = _ := by rw [hw']
  unfold positivePad negativePad
  omega

theorem carry_read_marker {w residual : ℕ} (hr : residual < 8) :
    (8 * w + residual) / 8 = w ∧ (8 * w + residual) / 4 % 2 = residual / 4 := by
  omega

/-- The ordinary binary carry calculation also permits either value of the first carry. -/
theorem carry_digit (v b : ℕ) (hb : b ≤ 1) :
    (v + b) / 2 = v / 2 + (v % 2) * b ∧
    (v + b) % 2 = (v % 2 + b) % 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp
  omega

theorem surviving_carry_emits_zero (v : ℕ) (hv : v % 2 = 1) : (v + 1) % 2 = 0 := by
  omega

def lowDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, a => a % 2 + 2 * lowDigits p (a / 2)

theorem enough_digits (p a : ℕ) (ha : a < 2 ^ p) : lowDigits p a = a := by
  induction p generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    unfold lowDigits
    omega
  | succ p ih =>
    rw [pow_succ] at ha
    rw [lowDigits, ih (a / 2) (by omega)]
    omega

def lowKernel (u rho v b : Bool) : Bool × Bool :=
  (v && b, (v && ((true ^^ b) ^^ u)) ^^ (u && rho))

def emit (u rho q : Bool) (pair : Bool × Bool) : Bool × Bool :=
  lowKernel u rho pair.2 (q ^^ pair.1)

theorem real_expansion_erases_scratch (u q v : Bool) :
    emit u false q (v, false) = (false, false) := by
  cases u <;> cases q <;> cases v <;> decide

theorem dummy_expansion_keeps_a_zero (u q v b : Bool) (h : v = false ∨ b = false) :
    (v && (emit u true q (v, b)).1) = false := by
  cases v <;> cases b <;> simp_all [emit, lowKernel]

theorem last_dummy_expansion :
    emit true true false (true, false) = (false, true) ∧
    emit true true false (false, true) = (false, true) := by decide

theorem dummy_residual_fits (v0 v1 v2 v3 : Bool) (h : (v0 && v1) = false) :
    4 * v0.toNat + 2 * v1.toNat + v2.toNat + v3.toNat ≤ 6 := by
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> simp_all

def zeroHole (base y : ℕ) : ℕ := 2 * (base * (y / base)) + y % base

theorem zero_hole_bound (base y : ℕ) : zeroHole base y ≤ 2 * y := by
  have h := Nat.mod_add_div y base
  unfold zeroHole
  omega

theorem shift_no_saturation {p i high low : ℕ} (base : ℕ) (hp : 4 ≤ p) (hi : i < p)
    (hh : high < 2 ^ (p - 4 + i)) (hl : low < 8) :
    zeroHole base (8 * high + low) < 2 ^ (2 * p - 1) := by
  have hs : p - 4 + i + 4 = p + i := by omega
  have hh' : 2 * (8 * high + low) < 2 ^ (p + i) := by
    rw [← hs, pow_add]
    norm_num
    omega
  have hpow : 2 ^ (p + i) ≤ 2 ^ (2 * p - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (lt_of_le_of_lt (zero_hole_bound _ _) hh').trans_le hpow

theorem reflection_has_margin {m h w : ℕ} (_hm : 0 < m) (hh : 4 * m ≤ h)
    (hw0 : m ≤ w) (hw1 : w < 3 * m) : w + 1 < h ∧ (h - 1 - w) + 1 < h := by
  omega

/-- `phaseHigh` and `phaseLow` are the new chronological phase bits. -/
theorem phase_rotation (phaseHigh phaseLow : Bool) :
    ((phaseHigh ^^ phaseLow).toNat * 2 + (!phaseLow).toNat) =
      (phaseHigh.toNat * 2 + phaseLow.toNat + 1) % 4 := by
  cases phaseHigh <;> cases phaseLow <;> decide

end PEqualNP.Research.QuarticRotatedCompiler

#print axioms PEqualNP.Research.QuarticRotatedCompiler.carry_word_of_expanded
#print axioms PEqualNP.Research.QuarticRotatedCompiler.positive_pad_sum
#print axioms PEqualNP.Research.QuarticRotatedCompiler.negative_pad_sum
#print axioms PEqualNP.Research.QuarticRotatedCompiler.padded_reflection
#print axioms PEqualNP.Research.QuarticRotatedCompiler.carry_digit
#print axioms PEqualNP.Research.QuarticRotatedCompiler.enough_digits
#print axioms PEqualNP.Research.QuarticRotatedCompiler.real_expansion_erases_scratch
#print axioms PEqualNP.Research.QuarticRotatedCompiler.dummy_expansion_keeps_a_zero
#print axioms PEqualNP.Research.QuarticRotatedCompiler.last_dummy_expansion
#print axioms PEqualNP.Research.QuarticRotatedCompiler.dummy_residual_fits
#print axioms PEqualNP.Research.QuarticRotatedCompiler.shift_no_saturation
#print axioms PEqualNP.Research.QuarticRotatedCompiler.reflection_has_margin
#print axioms PEqualNP.Research.QuarticRotatedCompiler.phase_rotation
