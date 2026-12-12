import Mathlib

namespace PEqualNP.Research.DegreeSixArithmeticPads

def modeM : Bool → Fin 8 → Fin 8
  | false => ![0, 1, 5, 5, 6, 7, 7, 7]
  | true => ![0, 1, 1, 1, 2, 3, 7, 7]

def modeN : Bool → Fin 8 → Fin 8
  | false => ![0, 2, 2, 2, 4, 6, 6, 6]
  | true => ![0, 1, 1, 2, 4, 5, 5, 6]

private def upperCode (x : Fin 16) : Fin 8 := ⟨x.val / 2, by omega⟩

def pad (f : Bool → Fin 8 → Fin 8) (direction : Bool) (x : Fin 16) : Nat :=
  let high := upperCode x
  2 * (f direction high).val +
    (if high.val.testBit 1 = high.val.testBit 0 then x.val % 2 else 0)

theorem pads_ordered (direction : Bool) :
    Monotone (pad modeM direction) ∧ Monotone (pad modeN direction) := by
  cases direction <;> decide

theorem pads_fix_zero_plane (direction : Bool) :
    ∀ x : Fin 16, x.val < 2 → pad modeM direction x = x.val ∧ pad modeN direction x = x.val := by
  cases direction <;> decide

private def bit (b : Bool) : Nat := if b then 1 else 0
private def code (a b c h : Bool) : Nat := 8 * bit a + 4 * bit b + 2 * bit c + bit h

private def carry (direction : Bool) (x : Fin 16) : Nat :=
  let a := x.val.testBit 3
  let b := x.val.testBit 2
  let c := x.val.testBit 1
  let h := x.val.testBit 0
  if direction then code (a || b) (! (a ^^ b)) (c || !b) (h || !b)
  else code (a && b) (a ^^ b) (!b && c) (!b && h)

private def copy (direction : Bool) (x : Fin 16) : Nat :=
  let a := x.val.testBit 3
  let b := x.val.testBit 2
  let c := x.val.testBit 1
  let h := x.val.testBit 0
  if direction then code a (b && c) b (h || !b)
  else code a (b || c) b (!b && h)

private def sample (f : Bool → Fin 16 → Nat) (u : Fin 32) : Nat :=
  f (u.val.testBit 4) ⟨u.val % 16, Nat.mod_lt _ (by decide)⟩

private def weight (mask : Fin 32) : Nat :=
  ((List.range 5).map (fun i => bit (mask.val.testBit i))).sum

/-- Boolean Möbius transform at the displayed support. -/
def coeff (f : Bool → Fin 16 → Nat) (i : Fin 4) (mask : Fin 32) : Bool :=
  (List.finRange 32).foldl (fun acc u =>
    acc ^^ (if u.val &&& mask.val = u.val then (sample f u).testBit i.val else false)) false

set_option maxHeartbeats 1000000 in
theorem pads_jointly_quadratic : ∀ (i : Fin 4) (mask : Fin 32), 2 < weight mask →
    coeff (pad modeM) i mask = false ∧ coeff (pad modeN) i mask = false := by
  decide

set_option maxHeartbeats 1000000 in
/-- The exact highest scheduler coefficient cancels on every quadratic monomial. -/
theorem quadratic_cancellation : ∀ (i : Fin 4) (mask : Fin 32), weight mask = 2 →
    (coeff carry i mask ^^ coeff copy i mask ^^
      coeff (pad modeM) i mask ^^ coeff (pad modeN) i mask) = false := by
  decide

end PEqualNP.Research.DegreeSixArithmeticPads

#print axioms PEqualNP.Research.DegreeSixArithmeticPads.pads_ordered
#print axioms PEqualNP.Research.DegreeSixArithmeticPads.pads_fix_zero_plane
#print axioms PEqualNP.Research.DegreeSixArithmeticPads.pads_jointly_quadratic
#print axioms PEqualNP.Research.DegreeSixArithmeticPads.quadratic_cancellation
