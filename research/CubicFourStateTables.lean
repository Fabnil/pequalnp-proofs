import Mathlib

namespace PEqualNP.Research.CubicFourStateTables

def output (code : Fin 256) (i : Nat) : Nat := code.val / 4 ^ i % 4

def ordered (code : Fin 256) : Prop :=
  output code 0 ≤ output code 1 ∧ output code 1 ≤ output code 2 ∧
    output code 2 ≤ output code 3

def p1 (code : Fin 256) : Nat := output code 0 ^^^ output code 1
def p2 (code : Fin 256) : Nat := output code 0 ^^^ output code 2
def parity (code : Fin 256) : Nat :=
  output code 0 ^^^ output code 1 ^^^ output code 2 ^^^ output code 3

def nonmark (code : Fin 256) : Prop :=
  2 < (Finset.univ.image (fun i : Fin 4 ↦ output code i.val)).card

def pack (a b c d : Nat) : Nat := a + 4*b + 16*c + 64*d

def lowTable (n b : Bool) : Nat := match n, b with
  | false, false => pack 0 0 2 3
  | false, true => pack 1 1 2 3
  | true, false => pack 0 1 2 2
  | true, true => pack 0 1 3 3

def highTable (l a n : Bool) : Nat := match l, a, n with
  | false, false, false => pack 0 0 1 3
  | false, false, true => pack 0 1 1 2
  | false, true, false => pack 0 2 3 3
  | false, true, true => pack 1 2 2 3
  | true, false, false => pack 0 0 1 2
  | true, false, true => pack 0 1 1 3
  | true, true, false => pack 0 2 2 3
  | true, true, true => pack 1 2 3 3

private def low (x : Nat) : Nat := x % 2
private def high (x : Nat) : Nat := x / 2 % 2

set_option maxRecDepth 4096 in
theorem parity_zero : ∀ code : Fin 256, ordered code → parity code = 0 →
    (nonmark code ↔ low (p1 code) = 1) ∧
    (nonmark code → code.val = pack 0 1 2 3) := by
  unfold ordered nonmark
  decide

set_option maxRecDepth 4096 in
theorem parity_one : ∀ code : Fin 256, ordered code → parity code = 1 →
    let n := low (p1 code)
    let b := low (p2 code)
    let m := high (p2 code)
    (nonmark code ↔ m = 1) ∧
    (m = 0 → n = b) ∧
    (nonmark code → code.val = lowTable (decide (n = 1)) (decide (b = 1)) ∧
      low (output code 0) = (1 - n) * b) := by
  unfold ordered nonmark
  decide

set_option maxRecDepth 4096 in
theorem parity_high : ∀ code : Fin 256, ordered code → high (parity code) = 1 →
    let l := low (parity code)
    let a := high (p1 code)
    let n := low (p1 code)
    let b := low (p2 code)
    let m := b ^^^ (l * a)
    high (p2 code) = a ∧
    (nonmark code ↔ m = 1) ∧
    (m = 0 → n = l * a) ∧
    (nonmark code → code.val =
      highTable (decide (l = 1)) (decide (a = 1)) (decide (n = 1)) ∧
      low (output code 0) = a * n) := by
  unfold ordered nonmark
  decide

set_option maxRecDepth 4096 in
theorem high_zero : ∀ code : Fin 256, ordered code → high (parity code) = 0 →
    high (p1 code) = 0 := by
  unfold ordered
  decide

end PEqualNP.Research.CubicFourStateTables

#print axioms PEqualNP.Research.CubicFourStateTables.parity_zero
#print axioms PEqualNP.Research.CubicFourStateTables.parity_one
#print axioms PEqualNP.Research.CubicFourStateTables.parity_high
#print axioms PEqualNP.Research.CubicFourStateTables.high_zero
