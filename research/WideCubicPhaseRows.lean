import Mathlib

namespace PEqualNP.Research.WideCubicPhaseRows

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private abbrev Row := BitVec 16
private abbrev Coeff := BitVec 5

private def bit (r : Row) (i : Nat) : Coeff :=
  (BitVec.ofBool (r.getLsbD i)).zeroExtend 5

private def quad (r : Row) (a b : Nat) : Coeff :=
  bit r (a + b) - bit r a - bit r b + bit r 0

private def triple (r : Row) (a b c : Nat) : Coeff :=
  bit r (a + b + c) - bit r (a + b) - bit r (a + c) - bit r (b + c) +
    bit r a + bit r b + bit r c - bit r 0

private def fourth (r : Row) : Coeff :=
  bit r 15 - bit r 14 - bit r 13 - bit r 11 - bit r 7 +
    bit r 12 + bit r 10 + bit r 9 + bit r 6 + bit r 5 + bit r 3 -
    bit r 8 - bit r 4 - bit r 2 - bit r 1 + bit r 0

-- A coefficient checked here is in [-8,8]. Nat zero means the integer case.
private def zeroCoeff (modulus : Nat) (v : Coeff) : Bool :=
  if modulus == 3 then
    v == 0#5 || v == 3#5 || v == 29#5 || v == 6#5 || v == 26#5
  else if modulus == 5 then
    v == 0#5 || v == 5#5 || v == 27#5
  else
    v == 0#5

private def quadratic (modulus : Nat) (r : Row) : Bool :=
  let p := if modulus == 3 then 3 else 0
  zeroCoeff p (triple r 1 2 4) &&
  zeroCoeff p (triple r 1 2 8) &&
  zeroCoeff p (triple r 1 4 8) &&
  zeroCoeff p (triple r 2 4 8) &&
  zeroCoeff p (fourth r)

private def rowPair (p : Nat) (l r : Row) (hs hu hv : Coeff) : Bool :=
  quadratic p l && quadratic p r &&
  zeroCoeff p (quad r 4 8 - quad l 4 8 - hs) &&
  zeroCoeff p (quad r 2 8 - quad l 2 8 - hu) &&
  zeroCoeff p (quad r 1 8 - quad l 1 8 - hv) &&
  zeroCoeff p (quad r 2 4 - quad l 2 4) &&
  zeroCoeff p (quad r 1 4 - quad l 1 4) &&
  zeroCoeff p (quad r 1 2 - quad l 1 2)

private def ordered3 (a b c : Row) : Bool :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
    (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15)].all
    fun (i, j) =>
      let value p := (BitVec.ofBool (a.getLsbD p)).append
        ((BitVec.ofBool (b.getLsbD p)).append (BitVec.ofBool (c.getLsbD p)))
      (value i).ule (value j)

private def ordinaryPrefix (l0 l1 l2 r0 r1 r2 : Row) : Bool :=
  l0 == 0xfff0#16 && l1 == 0xffcc#16 && l2 == 0xffaa#16 &&
  r0 == 0xf000#16 && r1 == 0x0f00#16 && r2 == 0xccf0#16

private def reflectedPrefix (l0 l1 l2 r0 r1 r2 : Row) : Bool :=
  l0 == 0xfff0#16 && l1 == 0xff0f#16 && l2 == 0xf0cc#16 &&
  r0 == 0xf000#16 && r1 == 0xcc00#16 && r2 == 0xaa00#16

private def prefixHyp (p : Nat) (l0 l1 l2 r0 r1 r2 : Row) : Bool :=
  rowPair p l0 r0 2#5 0#5 0#5 && rowPair p l1 r1 31#5 1#5 0#5 &&
  rowPair p l2 r2 31#5 1#5 1#5 && ordered3 l0 l1 l2 && ordered3 r0 r1 r2

theorem classifyPrefix (p : Nat) (hp : p = 0 ∨ p = 3 ∨ p = 5)
    (l0 l1 l2 r0 r1 r2 : Row) (h : prefixHyp p l0 l1 l2 r0 r1 r2 = true) :
    (ordinaryPrefix l0 l1 l2 r0 r1 r2 || reflectedPrefix l0 l1 l2 r0 r1 r2) = true := by
  rcases hp with rfl | rfl | rfl <;>
    simp only [prefixHyp, rowPair, quadratic, zeroCoeff, quad, triple, fourth, bit,
      ordered3, List.all_cons, List.all_nil, Bool.and_true, ordinaryPrefix, reflectedPrefix] at * <;>
    bv_decide (config := { timeout := 20 })

private def monotoneAt (r : Row) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (i, j) => (r.getLsbD i).not || r.getLsbD j

private def lowHalf := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
private def highHalf := [(8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15)]

private def ordinaryHyp (p : Nat) (l r : Row) : Bool :=
  rowPair p l r 31#5 1#5 1#5 &&
  monotoneAt l highHalf && monotoneAt r lowHalf &&
  monotoneAt l [(0, 1), (2, 3), (4, 5), (6, 7)] &&
  monotoneAt r [(8, 9), (9, 10), (10, 11), (12, 13), (13, 14), (14, 15)]

private def reflectedHyp (p : Nat) (l r : Row) : Bool :=
  rowPair p l r 31#5 1#5 1#5 &&
  monotoneAt l highHalf && monotoneAt r lowHalf &&
  monotoneAt l [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7)] &&
  monotoneAt r [(8, 9), (10, 11), (12, 13), (14, 15)]

theorem classifyOrdinary (p : Nat) (hp : p = 0 ∨ p = 3 ∨ p = 5)
    (l r : Row) (h : ordinaryHyp p l r = true) :
    (l == 0x00aa#16 && r == 0xccf0#16) ||
    (l == 0xffaa#16 && r == 0xccf0#16) ||
    (l == 0xf0aa#16 && r == 0xcc00#16) ||
    (l == 0xf0aa#16 && r == 0xccff#16) := by
  rcases hp with rfl | rfl | rfl <;>
    simp only [ordinaryHyp, rowPair, quadratic, zeroCoeff, quad, triple, fourth, bit,
      monotoneAt, lowHalf, highHalf, List.all_cons, List.all_nil, Bool.and_true] at * <;>
    bv_decide (config := { timeout := 20 })

theorem classifyReflected (p : Nat) (hp : p = 0 ∨ p = 3 ∨ p = 5)
    (l r : Row) (h : reflectedHyp p l r = true) :
    (l == 0x00cc#16 && r == 0xaaf0#16) ||
    (l == 0xffcc#16 && r == 0xaaf0#16) ||
    (l == 0xf0cc#16 && r == 0xaa00#16) ||
    (l == 0xf0cc#16 && r == 0xaaff#16) := by
  rcases hp with rfl | rfl | rfl <;>
    simp only [reflectedHyp, rowPair, quadratic, zeroCoeff, quad, triple, fourth, bit,
      monotoneAt, lowHalf, highHalf, List.all_cons, List.all_nil, Bool.and_true] at * <;>
    bv_decide (config := { timeout := 20 })

end PEqualNP.Research.WideCubicPhaseRows

#print axioms PEqualNP.Research.WideCubicPhaseRows.classifyPrefix
#print axioms PEqualNP.Research.WideCubicPhaseRows.classifyOrdinary
#print axioms PEqualNP.Research.WideCubicPhaseRows.classifyReflected
