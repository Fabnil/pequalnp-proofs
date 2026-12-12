import Mathlib

namespace PEqualNP.Research.TernaryQuarticPacket

def andRow (a b : ZMod 3) : ZMod 3 := a * b

def orRow (a b : ZMod 3) : ZMod 3 := a + b - a * b

def xorRow (a b : ZMod 3) : ZMod 3 := a + b - 2 * a * b

theorem carry_mixed (a b : ZMod 3) :
    a - orRow a b - orRow a b + andRow a b = b - a := by
  unfold orRow andRow
  ring_nf
  rw [show (3 : ZMod 3) = 0 by decide, show (2 : ZMod 3) = -1 by decide]
  ring

theorem head_mixed (a b : ZMod 3) :
    0 - (1 - xorRow a b) - (1 - xorRow a b) + xorRow a b = 1 := by
  unfold xorRow
  ring_nf
  rw [show -(2 : ZMod 3) = 1 by decide, show (3 : ZMod 3) = 0 by decide,
    show (6 : ZMod 3) = 0 by decide]
  ring

theorem tail_mixed (b z : ZMod 3) :
    b * z - (1 - b) * z - (b * z + 1 - b) + (1 - b) * z = b - 1 := by
  ring

def bval (b : Bool) : ZMod 3 := if b then 1 else 0

def carry (sign late a b : Bool) : Bool :=
  if sign && late then a else if sign || late then a || b else a && b

def emit (sign late a b : Bool) : Bool :=
  if sign && late then false else a ^^ b ^^ (sign || late)

def tail (half : ℕ) (sign late b : Bool) (t : ℕ) : ℕ :=
  if b == sign then t / 2 else if sign && !late then half - 1 else 0

def work (half : ℕ) (sign late a b : Bool) (t : ℕ) : ℕ :=
  2 * half * (carry sign late a b).toNat +
    half * (emit sign late a b).toNat + tail half sign late b t

def marker (sign late b : Bool) : Bool := if sign && late then b else sign

def probePad (sign b err : Bool) : Bool := if b = sign then sign ^^ err else sign

theorem gated_pad_polynomial (sign b err : Bool) :
    bval (probePad sign b err) =
      bval sign + (1 - bval b - bval sign) * bval err := by
  cases sign <;> cases b <;> cases err <;> decide

theorem within_band (half : ℕ) (sign late a b : Bool) (x y : ℕ) (ord : x ≤ y) :
    work half sign late a b x ≤ work half sign late a b y := by
  cases sign <;> cases late <;> cases a <;> cases b <;>
    simp [work, carry, emit, tail] at * <;> omega

theorem across_bands (half : ℕ) (sign late a b c d : Bool) (x y : ℕ)
    (hx : x < 2 * half) (hy : y < 2 * half)
    (ord : 2 * a.toNat + b.toNat < 2 * c.toNat + d.toNat) :
    work half sign late a b x ≤ work half sign late c d y := by
  cases sign <;> cases late <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [work, carry, emit, tail] at * <;> omega

theorem tie_scratch (half : ℕ) (sign late a b c d err₁ err₂ : Bool) (x y : ℕ)
    (hx : x < 2 * half) (hy : y < 2 * half)
    (ord : 2 * a.toNat + b.toNat < 2 * c.toNat + d.toNat)
    (tie : work half sign late a b x = work half sign late c d y) :
    (marker sign late b).toNat < (marker sign late d).toNat ∨
      (marker sign late b = marker sign late d ∧
        (probePad sign b err₁).toNat ≤ (probePad sign d err₂).toNat) := by
  cases sign <;> cases late <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [work, carry, emit, tail, marker, probePad] at * <;>
    first | omega | (cases err₁ <;> cases err₂ <;> decide)

theorem active_fibre (half : ℕ) (sign late a : Bool) (x y : ℕ)
    (tie : work half sign late a sign x = work half sign late a sign y) :
    x / 2 = y / 2 := by
  cases sign <;> cases late <;> cases a <;>
    simp [work, carry, emit, tail] at tie <;> omega

theorem late_digit (half : ℕ) (sign : Bool) (t : ℕ) :
    (carry sign true sign sign, emit sign true sign sign, tail half sign true sign t) =
      (sign, !sign, t / 2) := by
  cases sign <;> rfl

theorem live_bridge (half : ℕ) (sign : Bool) (t : ℕ) :
    (carry sign true true sign, emit sign true true sign, tail half sign true sign t) =
      (true, false, t / 2) := by
  cases sign <;> rfl

theorem overflow_bridge (half : ℕ) (t : ℕ) :
    work half false true true true t = 3 * half := by
  simp [work, carry, emit, tail]
  omega

theorem and_linear_trace (a b y : Bool) :
    (∃ u₁ u₂ u₃ : Bool,
      bval a - bval y = bval u₁ ∧
      bval b - bval y = bval u₂ ∧
      bval a + bval b - bval y = bval u₃) ↔ y = (a && b) := by
  cases a <;> cases b <;> cases y <;> decide

theorem flag_metadata (d h p : Bool) :
    (∃ c s : Bool, bval p + 2 * bval c = bval d + bval h ∧
      bval p + bval c + bval s = 1) ↔ p = (d ^^ h) := by
  cases d <;> cases h <;> cases p <;> decide

end PEqualNP.Research.TernaryQuarticPacket

#print axioms PEqualNP.Research.TernaryQuarticPacket.carry_mixed
#print axioms PEqualNP.Research.TernaryQuarticPacket.head_mixed
#print axioms PEqualNP.Research.TernaryQuarticPacket.tail_mixed
#print axioms PEqualNP.Research.TernaryQuarticPacket.gated_pad_polynomial
#print axioms PEqualNP.Research.TernaryQuarticPacket.within_band
#print axioms PEqualNP.Research.TernaryQuarticPacket.across_bands
#print axioms PEqualNP.Research.TernaryQuarticPacket.tie_scratch
#print axioms PEqualNP.Research.TernaryQuarticPacket.active_fibre
#print axioms PEqualNP.Research.TernaryQuarticPacket.late_digit
#print axioms PEqualNP.Research.TernaryQuarticPacket.live_bridge
#print axioms PEqualNP.Research.TernaryQuarticPacket.overflow_bridge
#print axioms PEqualNP.Research.TernaryQuarticPacket.and_linear_trace
#print axioms PEqualNP.Research.TernaryQuarticPacket.flag_metadata
